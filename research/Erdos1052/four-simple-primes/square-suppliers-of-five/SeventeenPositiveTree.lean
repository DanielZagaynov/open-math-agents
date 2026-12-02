import SeventeenTerminalRows0
import SeventeenTerminalRows1
import SeventeenTerminalRows2
import SeventeenTerminalRows3
import SeventeenTerminalRows4
import SeventeenTerminalRows5
import SeventeenTerminalRows6
import SeventeenTerminalRows7

/-! The complete split tree for the supplier 17 with a square at 19. -/

namespace Erdos1052SeventeenStates
open Erdos1052Seven

structure Deficits (n : ℕ) : Prop where
  leaf45 : Exact n fixed45 → Avoid n excluded45 → False
  leaf120 : Exact n fixed120 → Avoid n excluded120 → False
  leaf121 : Exact n fixed121 → Avoid n excluded121 → False
  leaf165 : Exact n fixed165 → Avoid n excluded165 → False
  leaf191 : Exact n fixed191 → Avoid n excluded191 → False
  leaf213 : Exact n fixed213 → Avoid n excluded213 → False
  leaf215 : Exact n fixed215 → Avoid n excluded215 → False
  leaf227 : Exact n fixed227 → Avoid n excluded227 → False
  leaf229 : Exact n fixed229 → Avoid n excluded229 → False
  leaf231 : Exact n fixed231 → Avoid n excluded231 → False
  leaf233 : Exact n fixed233 → Avoid n excluded233 → False
  leaf235 : Exact n fixed235 → Avoid n excluded235 → False
  leaf237 : Exact n fixed237 → Avoid n excluded237 → False
  leaf239 : Exact n fixed239 → Avoid n excluded239 → False
  leaf241 : Exact n fixed241 → Avoid n excluded241 → False
  leaf243 : Exact n fixed243 → Avoid n excluded243 → False
  leaf245 : Exact n fixed245 → Avoid n excluded245 → False
  leaf246 : Exact n fixed246 → Avoid n excluded246 → False
  leaf256 : Exact n fixed256 → Avoid n excluded256 → False
  leaf258 : Exact n fixed258 → Avoid n excluded258 → False
  leaf260 : Exact n fixed260 → Avoid n excluded260 → False
  leaf262 : Exact n fixed262 → Avoid n excluded262 → False
  leaf263 : Exact n fixed263 → Avoid n excluded263 → False
  leaf288 : Exact n fixed288 → Avoid n excluded288 → False
  leaf304 : Exact n fixed304 → Avoid n excluded304 → False
  leaf308 : Exact n fixed308 → Avoid n excluded308 → False
  leaf310 : Exact n fixed310 → Avoid n excluded310 → False
  leaf311 : Exact n fixed311 → Avoid n excluded311 → False
  leaf314 : Exact n fixed314 → Avoid n excluded314 → False
  leaf315 : Exact n fixed315 → Avoid n excluded315 → False
  leaf317 : Exact n fixed317 → Avoid n excluded317 → False
  leaf318 : Exact n fixed318 → Avoid n excluded318 → False
  leaf321 : Exact n fixed321 → Avoid n excluded321 → False
  leaf322 : Exact n fixed322 → Avoid n excluded322 → False
  leaf323 : Exact n fixed323 → Avoid n excluded323 → False

private theorem branch320 {n : ℕ} (_h : Context n) (_cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(59,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(41,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 61 = 2
  · exact ds.leaf321 (exact_cons hf decision) hx
  · exact ds.leaf322 hf (avoid_cons hx decision)

private theorem branch319 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(41,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 59 = 2
  · exact branch320 h cap ds (exact_cons hf decision) hx
  · exact ds.leaf323 hf (avoid_cons hx decision)

private theorem branch316 {n : ℕ} (_h : Context n) (_cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(71,2),(61,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 79 = 2
  · exact ds.leaf317 (exact_cons hf decision) hx
  · exact ds.leaf318 hf (avoid_cons hx decision)

private theorem branch313 {n : ℕ} (_h : Context n) (_cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(71,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(61,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 79 = 2
  · exact ds.leaf314 (exact_cons hf decision) hx
  · exact ds.leaf315 hf (avoid_cons hx decision)

private theorem branch312 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(61,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 71 = 2
  · exact branch313 h cap ds (exact_cons hf decision) hx
  · exact branch316 h cap ds hf (avoid_cons hx decision)

private theorem branch309 {n : ℕ} (_h : Context n) (_cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(101,2),(89,2),(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 109 = 2
  · exact ds.leaf310 (exact_cons hf decision) hx
  · exact ds.leaf311 hf (avoid_cons hx decision)

private theorem branch306 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(101,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(89,2),(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 109 = 2
  · exact count307 h cap (exact_cons hf decision) hx
  · exact ds.leaf308 hf (avoid_cons hx decision)

private theorem branch305 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(89,2),(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 101 = 2
  · exact branch306 h cap ds (exact_cons hf decision) hx
  · exact branch309 h cap ds hf (avoid_cons hx decision)

private theorem branch302 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(89,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(151,2),(149,2),(139,2),(131,2),(109,2),(101,2),(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 179 = 2
  · exact count303 h cap (exact_cons hf decision) hx
  · exact ds.leaf304 hf (avoid_cons hx decision)

private theorem branch300 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(89,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(149,2),(139,2),(131,2),(109,2),(101,2),(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 151 = 2
  · exact count301 h cap (exact_cons hf decision) hx
  · exact branch302 h cap ds hf (avoid_cons hx decision)

private theorem branch298 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(89,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(139,2),(131,2),(109,2),(101,2),(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 149 = 2
  · exact count299 h cap (exact_cons hf decision) hx
  · exact branch300 h cap ds hf (avoid_cons hx decision)

private theorem branch296 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(89,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(131,2),(109,2),(101,2),(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 139 = 2
  · exact count297 h cap (exact_cons hf decision) hx
  · exact branch298 h cap ds hf (avoid_cons hx decision)

private theorem branch294 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(89,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(109,2),(101,2),(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 131 = 2
  · exact count295 h cap (exact_cons hf decision) hx
  · exact branch296 h cap ds hf (avoid_cons hx decision)

private theorem branch292 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(89,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(101,2),(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 109 = 2
  · exact count293 h cap (exact_cons hf decision) hx
  · exact branch294 h cap ds hf (avoid_cons hx decision)

private theorem branch290 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(89,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 101 = 2
  · exact count291 h cap (exact_cons hf decision) hx
  · exact branch292 h cap ds hf (avoid_cons hx decision)

private theorem branch289 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(79,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 89 = 2
  · exact branch290 h cap ds (exact_cons hf decision) hx
  · exact branch305 h cap ds hf (avoid_cons hx decision)

private theorem branch286 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(181,2),(179,2),(151,2),(149,2),(139,2),(131,2),(109,2),(101,2),(89,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 191 = 2
  · exact count287 h cap (exact_cons hf decision) hx
  · exact ds.leaf288 hf (avoid_cons hx decision)

private theorem branch284 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(179,2),(151,2),(149,2),(139,2),(131,2),(109,2),(101,2),(89,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 181 = 2
  · exact excess285 h cap (exact_cons hf decision) hx
  · exact branch286 h cap ds hf (avoid_cons hx decision)

private theorem branch282 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(151,2),(149,2),(139,2),(131,2),(109,2),(101,2),(89,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 179 = 2
  · exact count283 h cap (exact_cons hf decision) hx
  · exact branch284 h cap ds hf (avoid_cons hx decision)

private theorem branch280 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(149,2),(139,2),(131,2),(109,2),(101,2),(89,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 151 = 2
  · exact count281 h cap (exact_cons hf decision) hx
  · exact branch282 h cap ds hf (avoid_cons hx decision)

private theorem branch278 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(139,2),(131,2),(109,2),(101,2),(89,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 149 = 2
  · exact count279 h cap (exact_cons hf decision) hx
  · exact branch280 h cap ds hf (avoid_cons hx decision)

private theorem branch276 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(131,2),(109,2),(101,2),(89,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 139 = 2
  · exact count277 h cap (exact_cons hf decision) hx
  · exact branch278 h cap ds hf (avoid_cons hx decision)

private theorem branch274 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(109,2),(101,2),(89,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 131 = 2
  · exact count275 h cap (exact_cons hf decision) hx
  · exact branch276 h cap ds hf (avoid_cons hx decision)

private theorem branch272 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(101,2),(89,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 109 = 2
  · exact count273 h cap (exact_cons hf decision) hx
  · exact branch274 h cap ds hf (avoid_cons hx decision)

private theorem branch270 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(89,2),(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 101 = 2
  · exact count271 h cap (exact_cons hf decision) hx
  · exact branch272 h cap ds hf (avoid_cons hx decision)

private theorem branch268 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 89 = 2
  · exact count269 h cap (exact_cons hf decision) hx
  · exact branch270 h cap ds hf (avoid_cons hx decision)

private theorem branch267 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(71,2),(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 79 = 2
  · exact branch268 h cap ds (exact_cons hf decision) hx
  · exact branch289 h cap ds hf (avoid_cons hx decision)

private theorem branch265 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(61,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 71 = 2
  · exact excess266 h cap (exact_cons hf decision) hx
  · exact branch267 h cap ds hf (avoid_cons hx decision)

private theorem branch264 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(59,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 61 = 2
  · exact branch265 h cap ds (exact_cons hf decision) hx
  · exact branch312 h cap ds hf (avoid_cons hx decision)

private theorem branch261 {n : ℕ} (_h : Context n) (_cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(59,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(101,2),(89,2),(79,2),(71,2),(61,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 109 = 2
  · exact ds.leaf262 (exact_cons hf decision) hx
  · exact ds.leaf263 hf (avoid_cons hx decision)

private theorem branch259 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(59,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(89,2),(79,2),(71,2),(61,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 101 = 2
  · exact ds.leaf260 (exact_cons hf decision) hx
  · exact branch261 h cap ds hf (avoid_cons hx decision)

private theorem branch257 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(59,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(79,2),(71,2),(61,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 89 = 2
  · exact ds.leaf258 (exact_cons hf decision) hx
  · exact branch259 h cap ds hf (avoid_cons hx decision)

private theorem branch254 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(79,2),(59,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(71,2),(61,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 181 = 2
  · exact count255 h cap (exact_cons hf decision) hx
  · exact ds.leaf256 hf (avoid_cons hx decision)

private theorem branch253 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(59,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(71,2),(61,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 79 = 2
  · exact branch254 h cap ds (exact_cons hf decision) hx
  · exact branch257 h cap ds hf (avoid_cons hx decision)

private theorem branch251 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(59,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(61,2),(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 71 = 2
  · exact excess252 h cap (exact_cons hf decision) hx
  · exact branch253 h cap ds hf (avoid_cons hx decision)

private theorem branch249 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(59,2),(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 61 = 2
  · exact excess250 h cap (exact_cons hf decision) hx
  · exact branch251 h cap ds hf (avoid_cons hx decision)

private theorem branch248 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(41,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 59 = 2
  · exact branch249 h cap ds (exact_cons hf decision) hx
  · exact branch264 h cap ds hf (avoid_cons hx decision)

private theorem branch247 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(31,2),(29,2)]) : False := by
  by_cases decision : n.factorization 41 = 2
  · exact branch248 h cap ds (exact_cons hf decision) hx
  · exact branch319 h cap ds hf (avoid_cons hx decision)

private theorem branch244 {n : ℕ} (_h : Context n) (_cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 521 = 2
  · exact ds.leaf245 (exact_cons hf decision) hx
  · exact ds.leaf246 hf (avoid_cons hx decision)

private theorem branch242 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 509 = 2
  · exact ds.leaf243 (exact_cons hf decision) hx
  · exact branch244 h cap ds hf (avoid_cons hx decision)

private theorem branch240 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 491 = 2
  · exact ds.leaf241 (exact_cons hf decision) hx
  · exact branch242 h cap ds hf (avoid_cons hx decision)

private theorem branch238 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 479 = 2
  · exact ds.leaf239 (exact_cons hf decision) hx
  · exact branch240 h cap ds hf (avoid_cons hx decision)

private theorem branch236 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 461 = 2
  · exact ds.leaf237 (exact_cons hf decision) hx
  · exact branch238 h cap ds hf (avoid_cons hx decision)

private theorem branch234 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 449 = 2
  · exact ds.leaf235 (exact_cons hf decision) hx
  · exact branch236 h cap ds hf (avoid_cons hx decision)

private theorem branch232 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 439 = 2
  · exact ds.leaf233 (exact_cons hf decision) hx
  · exact branch234 h cap ds hf (avoid_cons hx decision)

private theorem branch230 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 431 = 2
  · exact ds.leaf231 (exact_cons hf decision) hx
  · exact branch232 h cap ds hf (avoid_cons hx decision)

private theorem branch228 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(409,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 419 = 2
  · exact ds.leaf229 (exact_cons hf decision) hx
  · exact branch230 h cap ds hf (avoid_cons hx decision)

private theorem branch225 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(409,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(449,2),(439,2),(431,2),(419,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 461 = 2
  · exact count226 h cap (exact_cons hf decision) hx
  · exact ds.leaf227 hf (avoid_cons hx decision)

private theorem branch223 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(409,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(439,2),(431,2),(419,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 449 = 2
  · exact count224 h cap (exact_cons hf decision) hx
  · exact branch225 h cap ds hf (avoid_cons hx decision)

private theorem branch221 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(409,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(431,2),(419,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 439 = 2
  · exact count222 h cap (exact_cons hf decision) hx
  · exact branch223 h cap ds hf (avoid_cons hx decision)

private theorem branch219 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(409,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(419,2),(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 431 = 2
  · exact count220 h cap (exact_cons hf decision) hx
  · exact branch221 h cap ds hf (avoid_cons hx decision)

private theorem branch217 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(409,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 419 = 2
  · exact count218 h cap (exact_cons hf decision) hx
  · exact branch219 h cap ds hf (avoid_cons hx decision)

private theorem branch216 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(401,2),(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 409 = 2
  · exact branch217 h cap ds (exact_cons hf decision) hx
  · exact branch228 h cap ds hf (avoid_cons hx decision)

private theorem branch214 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(389,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 401 = 2
  · exact ds.leaf215 (exact_cons hf decision) hx
  · exact branch216 h cap ds hf (avoid_cons hx decision)

private theorem branch211 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(389,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 509 = 2
  · exact count212 h cap (exact_cons hf decision) hx
  · exact ds.leaf213 hf (avoid_cons hx decision)

private theorem branch209 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(389,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 491 = 2
  · exact count210 h cap (exact_cons hf decision) hx
  · exact branch211 h cap ds hf (avoid_cons hx decision)

private theorem branch207 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(389,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 479 = 2
  · exact count208 h cap (exact_cons hf decision) hx
  · exact branch209 h cap ds hf (avoid_cons hx decision)

private theorem branch205 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(389,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 461 = 2
  · exact count206 h cap (exact_cons hf decision) hx
  · exact branch207 h cap ds hf (avoid_cons hx decision)

private theorem branch203 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(389,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(439,2),(431,2),(419,2),(409,2),(401,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 449 = 2
  · exact count204 h cap (exact_cons hf decision) hx
  · exact branch205 h cap ds hf (avoid_cons hx decision)

private theorem branch201 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(389,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(431,2),(419,2),(409,2),(401,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 439 = 2
  · exact count202 h cap (exact_cons hf decision) hx
  · exact branch203 h cap ds hf (avoid_cons hx decision)

private theorem branch199 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(389,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(419,2),(409,2),(401,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 431 = 2
  · exact count200 h cap (exact_cons hf decision) hx
  · exact branch201 h cap ds hf (avoid_cons hx decision)

private theorem branch197 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(389,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(409,2),(401,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 419 = 2
  · exact count198 h cap (exact_cons hf decision) hx
  · exact branch199 h cap ds hf (avoid_cons hx decision)

private theorem branch195 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(389,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(401,2),(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 409 = 2
  · exact count196 h cap (exact_cons hf decision) hx
  · exact branch197 h cap ds hf (avoid_cons hx decision)

private theorem branch193 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(389,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 401 = 2
  · exact count194 h cap (exact_cons hf decision) hx
  · exact branch195 h cap ds hf (avoid_cons hx decision)

private theorem branch192 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(379,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 389 = 2
  · exact branch193 h cap ds (exact_cons hf decision) hx
  · exact branch214 h cap ds hf (avoid_cons hx decision)

private theorem branch189 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 521 = 2
  · exact count190 h cap (exact_cons hf decision) hx
  · exact ds.leaf191 hf (avoid_cons hx decision)

private theorem branch187 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 509 = 2
  · exact count188 h cap (exact_cons hf decision) hx
  · exact branch189 h cap ds hf (avoid_cons hx decision)

private theorem branch185 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 491 = 2
  · exact count186 h cap (exact_cons hf decision) hx
  · exact branch187 h cap ds hf (avoid_cons hx decision)

private theorem branch183 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 479 = 2
  · exact count184 h cap (exact_cons hf decision) hx
  · exact branch185 h cap ds hf (avoid_cons hx decision)

private theorem branch181 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 461 = 2
  · exact count182 h cap (exact_cons hf decision) hx
  · exact branch183 h cap ds hf (avoid_cons hx decision)

private theorem branch179 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 449 = 2
  · exact count180 h cap (exact_cons hf decision) hx
  · exact branch181 h cap ds hf (avoid_cons hx decision)

private theorem branch177 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(431,2),(419,2),(409,2),(401,2),(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 439 = 2
  · exact count178 h cap (exact_cons hf decision) hx
  · exact branch179 h cap ds hf (avoid_cons hx decision)

private theorem branch175 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(419,2),(409,2),(401,2),(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 431 = 2
  · exact count176 h cap (exact_cons hf decision) hx
  · exact branch177 h cap ds hf (avoid_cons hx decision)

private theorem branch173 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(409,2),(401,2),(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 419 = 2
  · exact count174 h cap (exact_cons hf decision) hx
  · exact branch175 h cap ds hf (avoid_cons hx decision)

private theorem branch171 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(401,2),(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 409 = 2
  · exact count172 h cap (exact_cons hf decision) hx
  · exact branch173 h cap ds hf (avoid_cons hx decision)

private theorem branch169 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(389,2),(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 401 = 2
  · exact count170 h cap (exact_cons hf decision) hx
  · exact branch171 h cap ds hf (avoid_cons hx decision)

private theorem branch167 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(379,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 389 = 2
  · exact count168 h cap (exact_cons hf decision) hx
  · exact branch169 h cap ds hf (avoid_cons hx decision)

private theorem branch166 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(349,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 379 = 2
  · exact branch167 h cap ds (exact_cons hf decision) hx
  · exact branch192 h cap ds hf (avoid_cons hx decision)

private theorem branch163 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 641 = 2
  · exact count164 h cap (exact_cons hf decision) hx
  · exact ds.leaf165 hf (avoid_cons hx decision)

private theorem branch161 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 631 = 2
  · exact count162 h cap (exact_cons hf decision) hx
  · exact branch163 h cap ds hf (avoid_cons hx decision)

private theorem branch159 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 601 = 2
  · exact count160 h cap (exact_cons hf decision) hx
  · exact branch161 h cap ds hf (avoid_cons hx decision)

private theorem branch157 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 599 = 2
  · exact count158 h cap (exact_cons hf decision) hx
  · exact branch159 h cap ds hf (avoid_cons hx decision)

private theorem branch155 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 571 = 2
  · exact count156 h cap (exact_cons hf decision) hx
  · exact branch157 h cap ds hf (avoid_cons hx decision)

private theorem branch153 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 569 = 2
  · exact count154 h cap (exact_cons hf decision) hx
  · exact branch155 h cap ds hf (avoid_cons hx decision)

private theorem branch151 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 67 = 3
  · exact count152 h cap (exact_cons hf decision) hx
  · exact branch153 h cap ds hf (avoid_cons hx decision)

private theorem branch149 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 23 = 4
  · exact count150 h cap (exact_cons hf decision) hx
  · exact branch151 h cap ds hf (avoid_cons hx decision)

private theorem branch147 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 521 = 2
  · exact count148 h cap (exact_cons hf decision) hx
  · exact branch149 h cap ds hf (avoid_cons hx decision)

private theorem branch145 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 509 = 2
  · exact count146 h cap (exact_cons hf decision) hx
  · exact branch147 h cap ds hf (avoid_cons hx decision)

private theorem branch143 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 491 = 2
  · exact count144 h cap (exact_cons hf decision) hx
  · exact branch145 h cap ds hf (avoid_cons hx decision)

private theorem branch141 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 479 = 2
  · exact count142 h cap (exact_cons hf decision) hx
  · exact branch143 h cap ds hf (avoid_cons hx decision)

private theorem branch139 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 461 = 2
  · exact count140 h cap (exact_cons hf decision) hx
  · exact branch141 h cap ds hf (avoid_cons hx decision)

private theorem branch137 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 449 = 2
  · exact count138 h cap (exact_cons hf decision) hx
  · exact branch139 h cap ds hf (avoid_cons hx decision)

private theorem branch135 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 439 = 2
  · exact count136 h cap (exact_cons hf decision) hx
  · exact branch137 h cap ds hf (avoid_cons hx decision)

private theorem branch133 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(419,2),(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 431 = 2
  · exact count134 h cap (exact_cons hf decision) hx
  · exact branch135 h cap ds hf (avoid_cons hx decision)

private theorem branch131 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(409,2),(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 419 = 2
  · exact count132 h cap (exact_cons hf decision) hx
  · exact branch133 h cap ds hf (avoid_cons hx decision)

private theorem branch129 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(401,2),(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 409 = 2
  · exact count130 h cap (exact_cons hf decision) hx
  · exact branch131 h cap ds hf (avoid_cons hx decision)

private theorem branch127 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(389,2),(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 401 = 2
  · exact count128 h cap (exact_cons hf decision) hx
  · exact branch129 h cap ds hf (avoid_cons hx decision)

private theorem branch125 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(379,2),(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 389 = 2
  · exact count126 h cap (exact_cons hf decision) hx
  · exact branch127 h cap ds hf (avoid_cons hx decision)

private theorem branch123 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(349,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 379 = 2
  · exact count124 h cap (exact_cons hf decision) hx
  · exact branch125 h cap ds hf (avoid_cons hx decision)

private theorem branch122 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(331,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 349 = 2
  · exact branch123 h cap ds (exact_cons hf decision) hx
  · exact branch166 h cap ds hf (avoid_cons hx decision)

private theorem branch119 {n : ℕ} (_h : Context n) (_cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(839,2),(829,2),(821,2),(809,2),(769,2),(761,2),(751,2),(739,2),(719,2),(709,2),(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 29 = 4
  · exact ds.leaf120 (exact_cons hf decision) hx
  · exact ds.leaf121 hf (avoid_cons hx decision)

private theorem branch117 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(829,2),(821,2),(809,2),(769,2),(761,2),(751,2),(739,2),(719,2),(709,2),(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 839 = 2
  · exact count118 h cap (exact_cons hf decision) hx
  · exact branch119 h cap ds hf (avoid_cons hx decision)

private theorem branch115 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(821,2),(809,2),(769,2),(761,2),(751,2),(739,2),(719,2),(709,2),(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 829 = 2
  · exact count116 h cap (exact_cons hf decision) hx
  · exact branch117 h cap ds hf (avoid_cons hx decision)

private theorem branch113 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(809,2),(769,2),(761,2),(751,2),(739,2),(719,2),(709,2),(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 821 = 2
  · exact count114 h cap (exact_cons hf decision) hx
  · exact branch115 h cap ds hf (avoid_cons hx decision)

private theorem branch111 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(769,2),(761,2),(751,2),(739,2),(719,2),(709,2),(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 809 = 2
  · exact count112 h cap (exact_cons hf decision) hx
  · exact branch113 h cap ds hf (avoid_cons hx decision)

private theorem branch109 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(761,2),(751,2),(739,2),(719,2),(709,2),(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 769 = 2
  · exact count110 h cap (exact_cons hf decision) hx
  · exact branch111 h cap ds hf (avoid_cons hx decision)

private theorem branch107 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(751,2),(739,2),(719,2),(709,2),(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 761 = 2
  · exact count108 h cap (exact_cons hf decision) hx
  · exact branch109 h cap ds hf (avoid_cons hx decision)

private theorem branch105 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(739,2),(719,2),(709,2),(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 751 = 2
  · exact count106 h cap (exact_cons hf decision) hx
  · exact branch107 h cap ds hf (avoid_cons hx decision)

private theorem branch103 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(719,2),(709,2),(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 739 = 2
  · exact count104 h cap (exact_cons hf decision) hx
  · exact branch105 h cap ds hf (avoid_cons hx decision)

private theorem branch101 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(709,2),(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 719 = 2
  · exact count102 h cap (exact_cons hf decision) hx
  · exact branch103 h cap ds hf (avoid_cons hx decision)

private theorem branch99 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(701,2),(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 709 = 2
  · exact count100 h cap (exact_cons hf decision) hx
  · exact branch101 h cap ds hf (avoid_cons hx decision)

private theorem branch97 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(691,2),(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 701 = 2
  · exact count98 h cap (exact_cons hf decision) hx
  · exact branch99 h cap ds hf (avoid_cons hx decision)

private theorem branch95 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(661,2),(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 691 = 2
  · exact count96 h cap (exact_cons hf decision) hx
  · exact branch97 h cap ds hf (avoid_cons hx decision)

private theorem branch93 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(659,2),(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 661 = 2
  · exact count94 h cap (exact_cons hf decision) hx
  · exact branch95 h cap ds hf (avoid_cons hx decision)

private theorem branch91 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(641,2),(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 659 = 2
  · exact count92 h cap (exact_cons hf decision) hx
  · exact branch93 h cap ds hf (avoid_cons hx decision)

private theorem branch89 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(631,2),(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 641 = 2
  · exact count90 h cap (exact_cons hf decision) hx
  · exact branch91 h cap ds hf (avoid_cons hx decision)

private theorem branch87 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(601,2),(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 631 = 2
  · exact count88 h cap (exact_cons hf decision) hx
  · exact branch89 h cap ds hf (avoid_cons hx decision)

private theorem branch85 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(599,2),(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 601 = 2
  · exact count86 h cap (exact_cons hf decision) hx
  · exact branch87 h cap ds hf (avoid_cons hx decision)

private theorem branch83 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(571,2),(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 599 = 2
  · exact count84 h cap (exact_cons hf decision) hx
  · exact branch85 h cap ds hf (avoid_cons hx decision)

private theorem branch81 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(569,2),(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 571 = 2
  · exact count82 h cap (exact_cons hf decision) hx
  · exact branch83 h cap ds hf (avoid_cons hx decision)

private theorem branch79 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(67,3),(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 569 = 2
  · exact count80 h cap (exact_cons hf decision) hx
  · exact branch81 h cap ds hf (avoid_cons hx decision)

private theorem branch77 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(23,4),(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 67 = 3
  · exact count78 h cap (exact_cons hf decision) hx
  · exact branch79 h cap ds hf (avoid_cons hx decision)

private theorem branch75 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(521,2),(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 23 = 4
  · exact count76 h cap (exact_cons hf decision) hx
  · exact branch77 h cap ds hf (avoid_cons hx decision)

private theorem branch73 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(509,2),(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 521 = 2
  · exact count74 h cap (exact_cons hf decision) hx
  · exact branch75 h cap ds hf (avoid_cons hx decision)

private theorem branch71 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(491,2),(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 509 = 2
  · exact count72 h cap (exact_cons hf decision) hx
  · exact branch73 h cap ds hf (avoid_cons hx decision)

private theorem branch69 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(479,2),(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 491 = 2
  · exact count70 h cap (exact_cons hf decision) hx
  · exact branch71 h cap ds hf (avoid_cons hx decision)

private theorem branch67 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(461,2),(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 479 = 2
  · exact count68 h cap (exact_cons hf decision) hx
  · exact branch69 h cap ds hf (avoid_cons hx decision)

private theorem branch65 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(449,2),(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 461 = 2
  · exact count66 h cap (exact_cons hf decision) hx
  · exact branch67 h cap ds hf (avoid_cons hx decision)

private theorem branch63 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(439,2),(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 449 = 2
  · exact count64 h cap (exact_cons hf decision) hx
  · exact branch65 h cap ds hf (avoid_cons hx decision)

private theorem branch61 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(431,2),(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 439 = 2
  · exact count62 h cap (exact_cons hf decision) hx
  · exact branch63 h cap ds hf (avoid_cons hx decision)

private theorem branch59 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(419,2),(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 431 = 2
  · exact count60 h cap (exact_cons hf decision) hx
  · exact branch61 h cap ds hf (avoid_cons hx decision)

private theorem branch57 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(409,2),(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 419 = 2
  · exact count58 h cap (exact_cons hf decision) hx
  · exact branch59 h cap ds hf (avoid_cons hx decision)

private theorem branch55 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(401,2),(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 409 = 2
  · exact count56 h cap (exact_cons hf decision) hx
  · exact branch57 h cap ds hf (avoid_cons hx decision)

private theorem branch53 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(389,2),(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 401 = 2
  · exact count54 h cap (exact_cons hf decision) hx
  · exact branch55 h cap ds hf (avoid_cons hx decision)

private theorem branch51 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(379,2),(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 389 = 2
  · exact count52 h cap (exact_cons hf decision) hx
  · exact branch53 h cap ds hf (avoid_cons hx decision)

private theorem branch49 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(349,2),(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 379 = 2
  · exact count50 h cap (exact_cons hf decision) hx
  · exact branch51 h cap ds hf (avoid_cons hx decision)

private theorem branch47 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(331,2),(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 349 = 2
  · exact count48 h cap (exact_cons hf decision) hx
  · exact branch49 h cap ds hf (avoid_cons hx decision)

private theorem branch46 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(311,2),(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 331 = 2
  · exact branch47 h cap ds (exact_cons hf decision) hx
  · exact branch122 h cap ds hf (avoid_cons hx decision)

private theorem branch44 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(271,2),(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 311 = 2
  · exact ds.leaf45 (exact_cons hf decision) hx
  · exact branch46 h cap ds hf (avoid_cons hx decision)

private theorem branch42 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(269,2),(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 271 = 2
  · exact excess43 h cap (exact_cons hf decision) hx
  · exact branch44 h cap ds hf (avoid_cons hx decision)

private theorem branch40 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(251,2),(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 269 = 2
  · exact excess41 h cap (exact_cons hf decision) hx
  · exact branch42 h cap ds hf (avoid_cons hx decision)

private theorem branch38 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(241,2),(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 251 = 2
  · exact excess39 h cap (exact_cons hf decision) hx
  · exact branch40 h cap ds hf (avoid_cons hx decision)

private theorem branch36 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(37,3),(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 241 = 2
  · exact excess37 h cap (exact_cons hf decision) hx
  · exact branch38 h cap ds hf (avoid_cons hx decision)

private theorem branch34 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(211,2),(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 37 = 3
  · exact excess35 h cap (exact_cons hf decision) hx
  · exact branch36 h cap ds hf (avoid_cons hx decision)

private theorem branch32 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(199,2),(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 211 = 2
  · exact excess33 h cap (exact_cons hf decision) hx
  · exact branch34 h cap ds hf (avoid_cons hx decision)

private theorem branch30 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(191,2),(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 199 = 2
  · exact excess31 h cap (exact_cons hf decision) hx
  · exact branch32 h cap ds hf (avoid_cons hx decision)

private theorem branch28 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(181,2),(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 191 = 2
  · exact excess29 h cap (exact_cons hf decision) hx
  · exact branch30 h cap ds hf (avoid_cons hx decision)

private theorem branch26 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(179,2),(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 181 = 2
  · exact excess27 h cap (exact_cons hf decision) hx
  · exact branch28 h cap ds hf (avoid_cons hx decision)

private theorem branch24 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(149,2),(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 179 = 2
  · exact excess25 h cap (exact_cons hf decision) hx
  · exact branch26 h cap ds hf (avoid_cons hx decision)

private theorem branch22 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(139,2),(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 149 = 2
  · exact excess23 h cap (exact_cons hf decision) hx
  · exact branch24 h cap ds hf (avoid_cons hx decision)

private theorem branch20 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(131,2),(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 139 = 2
  · exact excess21 h cap (exact_cons hf decision) hx
  · exact branch22 h cap ds hf (avoid_cons hx decision)

private theorem branch18 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(101,2),(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 131 = 2
  · exact excess19 h cap (exact_cons hf decision) hx
  · exact branch20 h cap ds hf (avoid_cons hx decision)

private theorem branch16 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(89,2),(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 101 = 2
  · exact excess17 h cap (exact_cons hf decision) hx
  · exact branch18 h cap ds hf (avoid_cons hx decision)

private theorem branch14 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(79,2),(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 89 = 2
  · exact excess15 h cap (exact_cons hf decision) hx
  · exact branch16 h cap ds hf (avoid_cons hx decision)

private theorem branch12 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(71,2),(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 79 = 2
  · exact excess13 h cap (exact_cons hf decision) hx
  · exact branch14 h cap ds hf (avoid_cons hx decision)

private theorem branch10 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(61,2),(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 71 = 2
  · exact excess11 h cap (exact_cons hf decision) hx
  · exact branch12 h cap ds hf (avoid_cons hx decision)

private theorem branch8 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(59,2),(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 61 = 2
  · exact excess9 h cap (exact_cons hf decision) hx
  · exact branch10 h cap ds hf (avoid_cons hx decision)

private theorem branch6 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(41,2),(29,2)]) : False := by
  by_cases decision : n.factorization 59 = 2
  · exact excess7 h cap (exact_cons hf decision) hx
  · exact branch8 h cap ds hf (avoid_cons hx decision)

private theorem branch4 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(31,2),(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(29,2)]) : False := by
  by_cases decision : n.factorization 41 = 2
  · exact excess5 h cap (exact_cons hf decision) hx
  · exact branch6 h cap ds hf (avoid_cons hx decision)

private theorem branch3 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n [(29,2)]) : False := by
  by_cases decision : n.factorization 31 = 2
  · exact branch4 h cap ds (exact_cons hf decision) hx
  · exact branch247 h cap ds hf (avoid_cons hx decision)

private theorem branch1 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (ds : Deficits n) (hf : Exact n [(19,2),(17,2),(11,2),(3,1),(5,1),(7,1),(13,1)])
    (hx : Avoid n []) : False := by
  by_cases decision : n.factorization 29 = 2
  · exact excess2 h cap (exact_cons hf decision) hx
  · exact branch3 h cap ds hf (avoid_cons hx decision)

theorem contradict_positive19 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hr : 17 ∈ odds n) (er : n.factorization 17 = 2) (e19 : n.factorization 19 = 2)
    (ds : Deficits n) : False := by
  have mand := Erdos1052SmallCore.mandatory_small h.pos h.balance h.simple_core h.binary h.low
    hr er (by rw [er]; decide)
  have e11 := mand 11 (Or.inl rfl) (by decide)
  have simple (p : ℕ) (mem : p ∈ core) := (Finset.mem_filter.mp (h.simple_core mem)).2
  apply branch1 h cap ds
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact e19
    · exact er
    · exact e11
    all_goals exact simple _ (by decide)
  · intro z hz
    simp at hz

#print axioms Erdos1052SeventeenStates.contradict_positive19

end Erdos1052SeventeenStates
