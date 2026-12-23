module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.List.Range

@[expose] public section

namespace Erdos542Proof.Mod120

/-!
# Concrete `M = 120`, `R = 11` certificate tables and 420-slot integer sweep-line checker

All lookup tables use direct pattern matching (O(1) kernel reduction) and exact integer floor/ceil
division (`Int.ediv`). Zero `native_decide`, zero `sorry`.
-/

def S_CERT : ℕ := 100000
def B_SCALE : ℕ := 1000000
def SCALE_INT : ℤ := 100000000000

def tNum : ℕ → ℕ
  | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 5 | 4 => 2 | 5 => 5
  | 6 => 3 | 7 => 4 | 8 => 5 | 9 => 6 | 10 => 7 | _ => 1

def tDen : ℕ → ℕ
  | 0 => 2 | 1 => 7 | 2 => 5 | 3 => 8 | 4 => 3 | 5 => 7
  | 6 => 4 | 7 => 5 | 8 => 6 | 9 => 7 | 10 => 8 | _ => 1

def stepVal : ℕ → ℕ
  | 0 => 840 | 1 => 735 | 2 => 700 | 3 => 672 | 4 => 630 | 5 => 588
  | 6 => 560 | 7 => 525 | 8 => 504 | 9 => 490 | 10 => 480 | _ => 420

def divVal : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6
  | 6 => 8 | 7 => 10 | 8 => 12 | 9 => 15 | 10 => 20 | 11 => 24
  | 12 => 30 | 13 => 40 | 14 => 60 | _ => 120

def divIdx : ℕ → ℕ
  | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5
  | 8 => 6 | 10 => 7 | 12 => 8 | 15 => 9 | 20 => 10 | 24 => 11
  | 30 => 12 | 40 => 13 | 60 => 14 | _ => 15

def qPlain : ℕ → ℕ
  | 0 => 12896 | 1 => 312 | 2 => 760 | 3 => 339 | 4 => 839 | 5 => 225
  | 6 => 398 | 7 => 199 | 8 => 287 | 9 => 384 | 10 => 230 | 11 => 407
  | 12 => 153 | 13 => 419 | 14 => 206 | _ => 481

def hVal : ℕ → ℕ → ℕ
  | 0, e => match e with | 0 => 100016 | 1 => 123190 | 2 => 100134 | 3 => 115520 | 4 => 115756 | 5 => 129833 | 6 => 123210 | 7 => 131915 | 8 => 100016 | 9 => 107290 | 10 => 149704 | 11 => 100016 | 12 => 157985 | 13 => 100016 | 14 => 107319 | _ => 100016
  | 1, e => match e with | 0 => 100016 | 1 => 132998 | 2 => 100016 | 3 => 133532 | 4 => 117398 | 5 => 141070 | 6 => 110800 | 7 => 152093 | 8 => 100016 | 9 => 100016 | 10 => 100016 | 11 => 158680 | 12 => 158891 | 13 => 136046 | 14 => 141335 | _ => 100016
  | 2, e => match e with | 0 => 100016 | 1 => 133103 | 2 => 150023 | 3 => 133711 | 4 => 117515 | 5 => 155169 | 6 => 149012 | 7 => 152211 | 8 => 150023 | 9 => 190742 | 10 => 100016 | 11 => 150023 | 12 => 150023 | 13 => 169594 | 14 => 221037 | _ => 150023
  | 3, e => match e with | 0 => 100145 | 1 => 133996 | 2 => 150023 | 3 => 133711 | 4 => 102902 | 5 => 150023 | 6 => 149012 | 7 => 158562 | 8 => 177393 | 9 => 150023 | 10 => 125991 | 11 => 150067 | 12 => 192910 | 13 => 160891 | 14 => 155464 | _ => 150023
  | 4, e => match e with | 0 => 100016 | 1 => 200031 | 2 => 150023 | 3 => 200031 | 4 => 117755 | 5 => 222526 | 6 => 200031 | 7 => 200031 | 8 => 241760 | 9 => 164335 | 10 => 265633 | 11 => 204966 | 12 => 249614 | 13 => 200031 | 14 => 293144 | _ => 200031
  | 5, e => match e with | 0 => 100016 | 1 => 200031 | 2 => 150087 | 3 => 200031 | 4 => 100239 | 5 => 222587 | 6 => 201389 | 7 => 256155 | 8 => 239740 | 9 => 142135 | 10 => 291131 | 11 => 200031 | 12 => 242473 | 13 => 200031 | 14 => 208365 | _ => 208365
  | 6, e => match e with | 0 => 100084 | 1 => 200031 | 2 => 115261 | 3 => 200031 | 4 => 100016 | 5 => 217601 | 6 => 201389 | 7 => 214219 | 8 => 200031 | 9 => 102174 | 10 => 241228 | 11 => 200031 | 12 => 204716 | 13 => 203994 | 14 => 271640 | _ => 200031
  | 7, e => match e with | 0 => 100016 | 1 => 200031 | 2 => 125445 | 3 => 200031 | 4 => 100016 | 5 => 200355 | 6 => 200031 | 7 => 214149 | 8 => 200031 | 9 => 102247 | 10 => 200031 | 11 => 205008 | 12 => 267986 | 13 => 200031 | 14 => 275517 | _ => 200031
  | 8, e => match e with | 0 => 100016 | 1 => 202387 | 2 => 125445 | 3 => 200031 | 4 => 100016 | 5 => 200031 | 6 => 203909 | 7 => 225351 | 8 => 260559 | 9 => 102174 | 10 => 200031 | 11 => 211940 | 12 => 279185 | 13 => 200031 | 14 => 344158 | _ => 200031
  | 9, e => match e with | 0 => 100016 | 1 => 202554 | 2 => 110733 | 3 => 200031 | 4 => 100016 | 5 => 279507 | 6 => 203909 | 7 => 229704 | 8 => 200031 | 9 => 100016 | 10 => 286850 | 11 => 200031 | 12 => 329782 | 13 => 202437 | 14 => 225401 | _ => 200031
  | _, e => match e with | 0 => 100016 | 1 => 202816 | 2 => 108755 | 3 => 200031 | 4 => 100186 | 5 => 279507 | 6 => 203831 | 7 => 249582 | 8 => 239009 | 9 => 145548 | 10 => 286850 | 11 => 202413 | 12 => 351177 | 13 => 202771 | 14 => 324316 | _ => 200031

def dhVal : ℕ → ℕ → ℤ
  | 0, e => match e with | 0 => -100016 | 1 => -123190 | 2 => -100134 | 3 => -115520 | 4 => -115756 | 5 => -129833 | 6 => -123210 | 7 => -131915 | 8 => -100016 | 9 => -107290 | 10 => -149704 | 11 => -100016 | 12 => -157985 | 13 => -100016 | 14 => -107319 | _ => -100016
  | 1, e => match e with | 0 => 0 | 1 => -9808 | 2 => 118 | 3 => -18012 | 4 => -1642 | 5 => -11237 | 6 => 12410 | 7 => -20178 | 8 => 0 | 9 => 7274 | 10 => 49688 | 11 => -58664 | 12 => -906 | 13 => -36030 | 14 => -34016 | _ => 0
  | 2, e => match e with | 0 => 0 | 1 => -105 | 2 => -50007 | 3 => -179 | 4 => -117 | 5 => -14099 | 6 => -38212 | 7 => -118 | 8 => -50007 | 9 => -90726 | 10 => 0 | 11 => 8657 | 12 => 8868 | 13 => -33548 | 14 => -79702 | _ => -50007
  | 3, e => match e with | 0 => -129 | 1 => -893 | 2 => 0 | 3 => 0 | 4 => 14613 | 5 => 5146 | 6 => 0 | 7 => -6351 | 8 => -27370 | 9 => 40719 | 10 => -25975 | 11 => -44 | 12 => -42887 | 13 => 8703 | 14 => 65573 | _ => 0
  | 4, e => match e with | 0 => 129 | 1 => -66035 | 2 => 0 | 3 => -66320 | 4 => -14853 | 5 => -72503 | 6 => -51019 | 7 => -41469 | 8 => -64367 | 9 => -14312 | 10 => -139642 | 11 => -54899 | 12 => -56704 | 13 => -39140 | 14 => -137680 | _ => -50008
  | 5, e => match e with | 0 => 0 | 1 => 0 | 2 => -64 | 3 => 0 | 4 => 17516 | 5 => -61 | 6 => -1358 | 7 => -56124 | 8 => 2020 | 9 => 22200 | 10 => -25498 | 11 => 4935 | 12 => 7141 | 13 => 0 | 14 => 84779 | _ => -8334
  | 6, e => match e with | 0 => -68 | 1 => 0 | 2 => 34826 | 3 => 0 | 4 => 223 | 5 => 4986 | 6 => 0 | 7 => 41936 | 8 => 39709 | 9 => 39961 | 10 => 49903 | 11 => 0 | 12 => 37757 | 13 => -3963 | 14 => -63275 | _ => 8334
  | 7, e => match e with | 0 => 68 | 1 => 0 | 2 => -10184 | 3 => 0 | 4 => 0 | 5 => 17246 | 6 => 1358 | 7 => 70 | 8 => 0 | 9 => -73 | 10 => 41197 | 11 => -4977 | 12 => -63270 | 13 => 3963 | 14 => -3877 | _ => 0
  | 8, e => match e with | 0 => 0 | 1 => -2356 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 324 | 6 => -3878 | 7 => -11202 | 8 => -60528 | 9 => 73 | 10 => 0 | 11 => -6932 | 12 => -11199 | 13 => 0 | 14 => -68641 | _ => 0
  | 9, e => match e with | 0 => 0 | 1 => -167 | 2 => 14712 | 3 => 0 | 4 => 0 | 5 => -79476 | 6 => 0 | 7 => -4353 | 8 => 60528 | 9 => 2158 | 10 => -86819 | 11 => 11909 | 12 => -50597 | 13 => -2406 | 14 => 118757 | _ => 0
  | 10, e => match e with | 0 => 0 | 1 => -262 | 2 => 1978 | 3 => 0 | 4 => -170 | 5 => 0 | 6 => 78 | 7 => -19878 | 8 => -38978 | 9 => -45532 | 10 => 0 | 11 => -2382 | 12 => -21395 | 13 => -334 | 14 => -98915 | _ => 0
  | _, e => match e with | 0 => 100016 | 1 => 202816 | 2 => 108755 | 3 => 200031 | 4 => 100186 | 5 => 279507 | 6 => 203831 | 7 => 249582 | 8 => 239009 | 9 => 145548 | 10 => 286850 | 11 => 202413 | 12 => 351177 | 13 => 202771 | 14 => 324316 | _ => 200031

def deltaVal : ℕ → ℕ → ℤ
  | 0, d => match d with | 0 => 100016 | 1 => 23174 | 2 => 118 | 3 => -7670 | 4 => 15740 | 5 => 6525 | 6 => 7690 | 7 => -7015 | 8 => -22147 | 9 => -8584 | 10 => 25459 | 11 => -7690 | 12 => 28011 | 13 => -57378 | 14 => -46308 | _ => 50075
  | 1, d => match d with | 0 => 0 | 1 => 9808 | 2 => -118 | 3 => 8204 | 4 => 1642 | 5 => 1547 | 6 => -30422 | 7 => 8728 | 8 => -19441 | 9 => -8798 | 10 => -78070 | 11 => 89086 | 12 => -11903 | 13 => 116140 | 14 => 122417 | _ => -208820
  | 2, d => match d with | 0 => 0 | 1 => 105 | 2 => 50007 | 3 => 74 | 4 => 117 | 5 => -36013 | 6 => 38033 | 7 => -104 | 8 => 35834 | 9 => 40602 | 10 => -192 | 11 => -96697 | 12 => -63582 | 13 => -4485 | 14 => 52854 | _ => 33454
  | 3, d => match d with | 0 => 129 | 1 => 764 | 2 => -129 | 3 => -893 | 4 => -14742 | 5 => -5910 | 6 => 0 | 7 => 20200 | 8 => 33409 | 9 => -25977 | 10 => 20517 | 11 => -27326 | 12 => 68552 | 13 => -34678 | 14 => -161493 | _ => 127577
  | 4, d => match d with | 0 => -129 | 1 => 66164 | 2 => 129 | 3 => 285 | 4 => 14982 | 5 => 6339 | 6 => -15301 | 7 => -39548 | 8 => -8421 | 9 => -670 | 10 => 97888 | 11 => 5833 | 12 => 9437 | 13 => -85201 | 14 => -8776 | _ => 6997
  | 5, d => match d with | 0 => 0 | 1 => 0 | 2 => 64 | 3 => 0 | 4 => -17516 | 5 => -3 | 6 => 1358 | 7 => 73640 | 8 => -2081 | 9 => -4748 | 10 => -30626 | 11 => -4273 | 12 => -58578 | 13 => -26856 | 14 => -44931 | _ => 122884
  | 6, d => match d with | 0 => 68 | 1 => -68 | 2 => -34894 | 3 => 0 | 4 => -291 | 5 => 29908 | 6 => 0 | 7 => -41645 | 8 => -34723 | 9 => -4844 | 10 => -7967 | 11 => 39709 | 12 => 14009 | 13 => 53866 | 14 => 143722 | _ => -165184
  | 7, d => match d with | 0 => -68 | 1 => 68 | 2 => 10252 | 3 => 0 | 4 => 68 | 5 => -27498 | 6 => -1358 | 7 => -138 | 8 => 17246 | 9 => -10179 | 10 => -41127 | 11 => 6335 | 12 => 90765 | 13 => 38592 | 14 => -35512 | _ => -47446
  | 8, d => match d with | 0 => 0 | 1 => 2356 | 2 => 0 | 3 => -2356 | 4 => 0 | 5 => -2680 | 6 => 3878 | 7 => 8846 | 8 => 63208 | 9 => -73 | 10 => -8846 | 11 => -57474 | 12 => 2750 | 13 => -3878 | 14 => 5436 | _ => -11167
  | 9, d => match d with | 0 => 0 | 1 => 167 | 2 => -14712 | 3 => -167 | 4 => 0 | 5 => 94021 | 6 => 0 | 7 => 4186 | 8 => -139837 | 9 => 12554 | 10 => 82633 | 11 => 48619 | 12 => -45619 | 13 => -84413 | 14 => -111983 | _ => 154551
  | _, d => match d with | 0 => 0 | 1 => 262 | 2 => -1978 | 3 => -262 | 4 => 170 | 5 => 1716 | 6 => -78 | 7 => 19446 | 8 => 39240 | 9 => 47340 | 10 => -19616 | 11 => -36518 | 12 => -45561 | 13 => 412 | 14 => 58158 | _ => -62731

def slots420 : List ℕ := [0, 60, 70, 84, 105, 120, 140, 168, 180, 210, 240, 252, 280, 300, 315, 336, 350, 360]

def jsAtSlot : ℕ → List ℕ
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | 60 => [10]
  | 70 => [9]
  | 84 => [3, 5, 8]
  | 105 => [1, 7]
  | 120 => [10]
  | 140 => [2, 6, 9]
  | 168 => [3, 5, 8]
  | 180 => [10]
  | 210 => [1, 4, 7, 9]
  | 240 => [10]
  | 252 => [3, 5, 8]
  | 280 => [2, 6, 9]
  | 300 => [10]
  | 315 => [1, 7]
  | 336 => [3, 5, 8]
  | 350 => [9]
  | 360 => [10]
  | _ => []

def evLoJ (ga t j : ℕ) : ℤ :=
  let st := stepVal j
  if t % st == 0 then
    let k := t / st
    if 0 < k then (dhVal j (divIdx (Nat.gcd (k * ga) 120)) * (B_SCALE : ℤ)) / (k : ℤ)
    else 0
  else 0

def evHiJ (ga t j : ℕ) : ℤ :=
  let st := stepVal j
  if t % st == 0 then
    let k := t / st
    if 0 < k then -((-(dhVal j (divIdx (Nat.gcd (k * ga) 120)) * (B_SCALE : ℤ))) / (k : ℤ))
    else 0
  else 0

def sumEvLo (ga t : ℕ) : List ℕ → ℤ
  | [] => 0
  | j :: js => evLoJ ga t j + sumEvLo ga t js

def sumEvHi (ga t : ℕ) : List ℕ → ℤ
  | [] => 0
  | j :: js => evHiJ ga t j + sumEvHi ga t js

def stepSlotsLo (ga q : ℕ) : List ℕ → ℤ → Option ℤ
  | [], acc => some acc
  | r :: rs, acc =>
    let acc' := acc + sumEvLo ga (420 * q + r) (jsAtSlot r)
    if SCALE_INT ≤ acc' then stepSlotsLo ga q rs acc' else none

def runSweepLo (ga : ℕ) : ℕ → ℕ → ℤ → Option ℤ
  | _, 0, acc => some acc
  | q, n + 1, acc =>
    match stepSlotsLo ga q slots420 acc with
    | some acc' => runSweepLo ga (q + 1) n acc'
    | none => none

def stepSlotsBoth (q : ℕ) : List ℕ → ℤ → ℤ → Option (ℤ × ℤ)
  | [], accLo, accHi => some (accLo, accHi)
  | r :: rs, accLo, accHi =>
    let t := 420 * q + r
    let js := jsAtSlot r
    let accLo' := accLo + sumEvLo 1 t js
    let accHi' := accHi + sumEvHi 1 t js
    let okLo := decide (SCALE_INT ≤ accLo')
    let okHi := if r == 0 && decide (201 ≤ q ∧ q ≤ 6717) then
      decide (accHi' * 4620 < 4699 * SCALE_INT)
    else if r == 0 then decide (SCALE_INT ≤ accHi') else true
    if okLo && okHi then stepSlotsBoth q rs accLo' accHi' else none

def runSweepBoth : ℕ → ℕ → ℤ → ℤ → Option (ℤ × ℤ)
  | _, 0, accLo, accHi => some (accLo, accHi)
  | q, n + 1, accLo, accHi =>
    match stepSlotsBoth q slots420 accLo accHi with
    | some (accLo', accHi') => runSweepBoth (q + 1) n accLo' accHi'
    | none => none

lemma runSweepLo_add (ga q n1 n2 : ℕ) (acc0 acc1 acc2 : ℤ)
    (h1 : runSweepLo ga q n1 acc0 = some acc1)
    (h2 : runSweepLo ga (q + n1) n2 acc1 = some acc2) :
    runSweepLo ga q (n1 + n2) acc0 = some acc2 := by
  induction n1 generalizing q acc0 with
  | zero =>
    simp only [runSweepLo, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | succ n1 ih =>
    simp only [runSweepLo] at h1
    cases hs : stepSlotsLo ga q slots420 acc0 with
    | none => simp [hs] at h1
    | some acc' =>
      simp only [hs] at h1
      have hrew : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
      rw [hrew, runSweepLo, hs]
      have hq : q + 1 + n1 = q + (n1 + 1) := by omega
      exact ih (q + 1) acc' h1 (hq ▸ h2)

lemma runSweepBoth_add (q n1 n2 : ℕ) (lo0 hi0 lo1 hi1 lo2 hi2 : ℤ)
    (h1 : runSweepBoth q n1 lo0 hi0 = some (lo1, hi1))
    (h2 : runSweepBoth (q + n1) n2 lo1 hi1 = some (lo2, hi2)) :
    runSweepBoth q (n1 + n2) lo0 hi0 = some (lo2, hi2) := by
  induction n1 generalizing q lo0 hi0 with
  | zero =>
    simp only [runSweepBoth, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
  | succ n1 ih =>
    simp only [runSweepBoth] at h1
    cases hs : stepSlotsBoth q slots420 lo0 hi0 with
    | none => simp [hs] at h1
    | some p =>
      rcases p with ⟨lo', hi'⟩
      simp only [hs] at h1
      have hrew : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
      rw [hrew, runSweepBoth, hs]
      have hq : q + 1 + n1 = q + (n1 + 1) := by omega
      exact ih (q + 1) lo' hi' h1 (hq ▸ h2)

/-! ### Small finite structural checks (instant `decide`) -/

def checkMobiusId : Bool :=
  (List.range 11).all fun j ↦
    (List.range 16).all fun ei ↦
      let e := divVal ei
      let recSum : ℤ := (List.range 16).foldl (fun acc di ↦
        if e % divVal di == 0 then
          acc + (List.range (j + 1)).foldl (fun s i ↦ s + deltaVal i di) 0
        else acc) 0
      recSum == (hVal j ei : ℤ)

lemma mobius_id_ok : checkMobiusId = true := by decide

lemma step_mul_eq :
    (List.range 12).all (fun j ↦ stepVal j * tNum j == 420 * tDen j) = true := by decide

lemma divIdx_divVal_ok :
    (List.range 16).all (fun i ↦ divIdx (divVal i) == i) = true := by decide

lemma divVal_dvd_120_ok :
    (List.range 16).all (fun i ↦ 120 % divVal i == 0 && decide (0 < divVal i)) = true := by decide

lemma dvd_120_mem_divVal_ok :
    (List.range 121).all (fun d ↦
      if d == 0 || 120 % d != 0 then true else divVal (divIdx d) == d) = true := by decide

lemma dhVal_eq_ok :
    (List.range 11).all (fun j ↦ (List.range 16).all (fun e ↦
      dhVal j e == (if j == 0 then 0 else (hVal (j - 1) e : ℤ)) - (hVal j e : ℤ))) = true := by
  decide

lemma dhVal_11_ok :
    (List.range 16).all (fun e ↦ dhVal 11 e == (hVal 10 e : ℤ)) = true := by decide

def allFrom (p : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => p a && allFrom p (a + 1) k

lemma allFrom_true {p : ℕ → Bool} {a k : ℕ} (h : allFrom p a k = true) :
    ∀ n, a ≤ n → n < a + k → p n = true := by
  induction k generalizing a with
  | zero => intro n h1 h2; omega
  | succ k ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    intro n h1 h2
    by_cases heq : n = a
    · exact heq ▸ h.1
    · exact ih h.2 n (by omega) (by omega)

def checkSlotComplete (r : ℕ) : Bool :=
  (List.range 12).all (fun j ↦
    if r % Nat.gcd (stepVal j) 420 == 0 then (jsAtSlot r).contains j else true) &&
  (if (jsAtSlot r).isEmpty then true else slots420.contains r)

lemma slot_comp_1 : allFrom checkSlotComplete 0 105 = true := by decide
lemma slot_comp_2 : allFrom checkSlotComplete 105 105 = true := by decide
lemma slot_comp_3 : allFrom checkSlotComplete 210 105 = true := by decide
lemma slot_comp_4 : allFrom checkSlotComplete 315 105 = true := by decide

lemma checkSlotComplete_all (r : ℕ) (hr : r < 420) : checkSlotComplete r = true := by
  by_cases h1 : r < 105
  · exact allFrom_true slot_comp_1 r (Nat.zero_le r) h1
  · by_cases h2 : r < 210
    · exact allFrom_true slot_comp_2 r (by omega) h2
    · by_cases h3 : r < 315
      · exact allFrom_true slot_comp_3 r (by omega) h3
      · exact allFrom_true slot_comp_4 r (by omega) hr

lemma jsAtSlot_nodup_lt_ok :
    slots420.all (fun r ↦ (jsAtSlot r).all (fun j ↦ decide (j < 12))) = true := by decide

lemma jsAtSlot_nodup (r : ℕ) : (jsAtSlot r).Nodup := by
  unfold jsAtSlot
  split <;> decide

lemma slots420_strict_mono : slots420.Pairwise (· < ·) := by decide

lemma slots420_lt_420 : ∀ r ∈ slots420, r < 420 := by decide

lemma step_strict_anti_ok :
    (List.range 11).all (fun j ↦ decide (stepVal (j + 1) < stepVal j)) = true := by decide

lemma t_strict_mono_ok :
    (List.range 11).all (fun j ↦
      decide (0 < tNum j ∧ 0 < tDen j ∧ tNum j * tDen (j + 1) < tNum (j + 1) * tDen j)) = true := by
  decide

end Erdos542Proof.Mod120

end
