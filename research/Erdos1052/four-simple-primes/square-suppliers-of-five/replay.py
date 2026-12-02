"""Compile the four registered ancestors, then check the square-supplier exclusions."""
import argparse
import hashlib
import os
from pathlib import Path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ANCESTORS = {
    "Erdos1052.erdos_1052.R3": "8eb9079f2b6671199479a654ee50c623febb493a",
    "Erdos1052.erdos_1052.R3.H2.R3": "0418011bb0a6c42bd0f75b396634010a105c86ea",
    "Erdos1052.erdos_1052.R3.H2.R3.H3.R3": "12cf22858ae5619ee1c2e22aa6e02698ddcffa65",
    "Erdos1052.erdos_1052.R3.H2.R3.H3.R3.H4.R2": "865e710137f399f805085d35b08bc45461a25975",
}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, help="Left to Solve checkout with the pinned reductions")
    parser.add_argument("project", type=Path, help="Matching formal-conjectures checkout with Mathlib built")
    a = parser.parse_args()
    project = a.project.resolve()
    version = (project/"lean-toolchain").read_text().strip()
    if not version.endswith(":v4.33.1"):
        raise ValueError("Expected Lean 4.33.1, found "+version)
    def lake(*args):
        return subprocess.check_output(["lake","env",*args],cwd=project,text=True).strip()
    lean = Path(lake("lean","--print-prefix"))/"bin/lean"
    with TemporaryDirectory(prefix="fixed-core-") as scratch:
        dest = Path(scratch)
        env = os.environ | {"LEAN_PATH":str(dest)+os.pathsep+lake("printenv","LEAN_PATH")}
        (dest/"OMAReductions").mkdir()
        def check(source):
            subprocess.run([lean,"-j","2","--root="+str(dest),"-o",source.with_suffix(".olean"),source],
                           cwd=project,env=env,check=True)
        for target,digest in ANCESTORS.items():
            raw = (a.repository/"reductions"/(target+".lean")).read_bytes()
            if hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()!=digest:
                raise ValueError("Different official reduction "+target)
            file = dest/"OMAReductions"/("R_"+target.replace(".","_")+".lean")
            file.write_bytes(raw)
            check(file)
        for module in ('FixedCore', 'NoSeventeen', 'ThirtySeven', 'FortyOne', 'Early13', 'Triple', 'LowGain', 'ProgressionTail', 'SieveTail', 'RefinedEnvelope', 'SaturationRefined', 'Suppliers14', 'Sieve210', 'Envelope210', 'Cost197', 'Ordered197', 'FastScanProof197', 'Data197', 'FastRowsCommon197', 'FastRowsBlock0', 'FastRowsBlock1', 'FastRowsBlock2', 'FastRowsBlock3', 'FastRowsTotal197', 'RawRows197', 'DualBound', 'Rows197', 'NaturalAdmissible', 'QuickLegalCommon', 'QuickLegalBlock0', 'QuickLegalBlock1', 'QuickLegalBlock2', 'QuickLegalBlock3', 'QuickLegalBlock4', 'QuickLegalBlock5', 'QuickLegalBlock6', 'QuickLegalBlock7', 'QuickLegalBlock8', 'QuickLegalBlock9', 'QuickLegalBlock10', 'Legal197', 'DonorRow', 'MatrixRow', 'Leaf197_0', 'Leaf197_1', 'Leaf197_2', 'Leaf197_3', 'Tree197', 'Close197', 'Suppliers13', 'SmallCore', 'SevenProduct', 'SevenCases', 'SevenSupport', 'Seven', 'EightSupport', 'EightCases', 'Eight', 'RepeatCertificateSupport', 'SeventeenLedger', 'RepeatBonus', 'SeventeenStates', 'SeventeenLeafStates', 'SeventeenTerminal', 'SeventeenTerminalPrimes', 'SeventeenTerminalRows0', 'SeventeenTerminalRows1', 'SeventeenTerminalRows2', 'SeventeenTerminalRows3', 'SeventeenTerminalRows4', 'SeventeenTerminalRows5', 'SeventeenTerminalRows6', 'SeventeenTerminalRows7', 'SeventeenPositiveTree', 'SeventeenDeficitCore', 'SeventeenDeficitBatch0', 'SeventeenDeficitBatch1', 'SeventeenDeficitBatch2', 'SeventeenPrimeBlocks', 'SeventeenDeficitBlocks', 'SeventeenDeficitBatch3', 'SeventeenDeficitBatch4', 'SeventeenDeficitBatch5', 'SeventeenDeficitBatch6', 'SeventeenDeficitBatch7', 'SeventeenDeficits', 'LargeSupplierTwelve', 'Supplier23Twelve', 'SeventeenNo19', 'Twelve', 'CubeCost173', 'CubeData173', 'CubeLegalCommon', 'CubeLegalRows0', 'CubeLegalRows1', 'CubeLegalRows2', 'CubeLegalRows3', 'CubeLegalRows4', 'CubeLegalRows5', 'CubeLegalRows6', 'CubeLegalRows7', 'CubeLegalRows8', 'CubeLegal173', 'CubeScan173', 'CubeRowGroup0', 'CubeRowGroup1', 'CubeRowGroup2', 'CubeRowGroup3', 'CubeRowGroup4', 'CubeRowGroup5', 'CubeRowGroup6', 'CubeRowGroup7', 'CubeRows173', 'CubeBound0', 'CubeBound1', 'CubeBound2', 'CubeBound3', 'CubeTree173', 'GlobalTwoSquares', 'CubeSingleDonor', 'CubeReturn', 'CubeBinary173', 'CubeClose173', 'CubeRepeatedLedger', 'CubeRepeated173', 'CubeRepeatedShift', 'ExteriorPrimeCut', 'ExteriorReach', 'FourCoreParity', 'FourCoreSplit', 'FourCoreSurplus', 'NoSingleton173', 'HighGain103', 'SecondSplit173', 'SplitMass173'):
            proof = dest/(module+".lean")
            copyfile(HERE/proof.name,proof)
            check(proof)

if __name__ == "__main__":
    main()
