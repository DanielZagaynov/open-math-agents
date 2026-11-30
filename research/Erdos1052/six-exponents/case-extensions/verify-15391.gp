C = read("15391-256-ecpp.gp");
if (C[1][1] != (15391^256 + 1)/2 || #C != 135, quit(1));
if (!primecertisvalid(C), quit(1));
print("PARI verified the 135-step ECPP certificate for (15391^256+1)/2.");
quit(0);
