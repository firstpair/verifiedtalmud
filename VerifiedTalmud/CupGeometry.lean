import VerifiedTalmud.Catalog
/-! Babylonian Pesachim 109a:7–109b:1 and Jerusalem Shabbat 8:1:8,
Pesachim 10:1:14, Shekalim 3:2:8. Preserve the two different heights. MODEL: rectangular
volumes in thirtieths of a cubic fingerbreadth, with local finger units
identified only when comparing numbers. Token lists checked on export. -/
namespace Talmud.CupGeometry
open Catalog
def bavli : List String := ["אצבעים", "על", "אצבעים", "ברום", "אצבעים", "וחצי", "אצבע", "וחומש", "אצבע"]
def shabbat : List String := ["אֶצְבָּעַיִם", "עַל", "אֶצְבָּעַיִים", "עַל", "רוּם", "אֶצְבַּע", "וּמֶחֱצָה", "וּשְׁלִישׁ", "אֶצְבַּע."]
def pesachim : List String := ["אֶצְבָּעַיִים", "עַל", "אֶצְבָּעַיִים", "עַל", "רוּם", "אֶצְבַּע", "וּמֶחֱצָה", "וּשְׁלִישׁ", "אֶצְבַּע."]

def shekalim : List String := ["אֶצְבָּעַיִים", "עַל", "אֶצְבָּעַיִים", "עַל", "רוּם", "אֶצְבַּע", "וּמֶחֱצָה", "וּשְׁלִישׁ", "אֶצְבַּע."]

def two (s : String) := s == "אצבעים" || s == "אֶצְבָּעַיִם" || s == "אֶצְבָּעַיִים"
def height : List String → Option Nat
  | ["ברום","אצבעים","וחצי","אצבע","וחומש","אצבע"] => some (2*30+15+6)
  | ["עַל","רוּם",one,"וּמֶחֱצָה",third,"אֶצְבַּע."] =>
    if (one == "אֶצְבַּע" || one == "אֶצְבַּע") && (third == "וּשְׁלִישׁ" || third == "וּשְׁלִישׁ" ) then some (30+15+10) else none
  | _ => none

def volume : List String → Option Nat
  | x :: byWord :: y :: rest =>
    if two x && (byWord == "על" || byWord == "עַל") && two y then
      (height rest).map (fun h => 2*2*h)
    else none
  | _ => none

def reading (p : Person) (words : List String) (v : Nat) :=
  ((p = «rav-chisda» ∧ words = bavli) ∨
   ((p = «rabbi-yehudah-b-pazi» ∨ p = «shmuel-(amora)») ∧ (words = shabbat ∨ words = pesachim)) ∨
   (p = «rebbi-yose-b-pazi» ∧ words = shekalim)) ∧
   volume words = some v

theorem decoding :
    reading «rav-chisda» bavli 324 ∧
    reading «rabbi-yehudah-b-pazi» shabbat 220 ∧
    reading «shmuel-(amora)» pesachim 220 := by unfold reading; decide

theorem shekalim_variant :
    reading «rebbi-yose-b-pazi» shekalim 220 ∧ shekalim ≠ shabbat ∧ shekalim ≠ pesachim ∧
    ¬ reading «rabbi-yehudah-b-pazi» shekalim 220 := by unfold reading; decide

theorem variants : shabbat ≠ pesachim ∧ volume shabbat = volume pesachim ∧
    volume shabbat ≠ volume bavli := by decide

theorem parallel (n : Nat) :
    (reading «shmuel-(amora)» shabbat n ↔ reading «rabbi-yehudah-b-pazi» pesachim n) ∧
    (reading «shmuel-(amora)» shabbat n ↔ n = 220) := by
  have hs : volume shabbat = some 220 := by decide
  have hp : volume pesachim = some 220 := by decide
  simp [reading,hs,hp,eq_comm]

theorem comparison (a b : Nat) (h : reading «rav-chisda» bavli a)
    (k : reading «shmuel-(amora)» shabbat b) :
    a-b = 104 ∧ 55*a = 81*b ∧ 2*a < 3*b := by
  have e := (decoding.1.2.symm.trans h.2)
  have f := (decoding.2.1.2.symm.trans k.2)
  simp at e f; omega

-- Additional conversion assumptions: 24 fingers per cubit and
-- 6 kav per se'a, 4 log per kav, 4 quarter-log units per log.
def bath := 30*(24*24*(3*24))
def count := 40*6*4*4

theorem bath_fit (n : Nat) (h : reading «rav-chisda» bavli n) :
    n*count = bath ∧ ∀ m, n*m = bath → m = count := by
  have e := Option.some.inj (decoding.1.2.symm.trans h.2)
  subst n
  simp [count,bath]; omega

theorem calibration (n : Nat) : n*count = bath ↔ reading «rav-chisda» bavli n := by
  constructor
  · intro h
    have e : n = 324 := by unfold count bath at h; omega
    exact e.symm ▸ decoding.1
  · exact fun h => (bath_fit n h).1

theorem remainder (n : Nat) (h : reading «rabbi-yehudah-b-pazi» pesachim n) :
    bath % n = 60 ∧ ¬ ∃ m, bath = m*n := by
  have e := Option.some.inj (decoding.2.2.2.symm.trans h.2)
  subst n
  simp [bath]; omega
end Talmud.CupGeometry
