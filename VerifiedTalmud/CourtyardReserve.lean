import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 60a:16. Rav Ḥama bar Gurya reports Rav following Rabbi Shimon, against the corrected one-house reading of Rabbi Yitzḥak.
MODEL: Three candidate courtyards, with two houses in each as supplied by the English gloss on Rabbi Shimon. Empty slots are allowed in the model.
-/
namespace Talmud.CourtyardReserve
open Catalog

def enough (v : Person) (a b c : Nat) :=
  v=«rav-hama-b-gurya» ∧ 2≤a ∧ 2≤b ∧ 2≤c

theorem exactSix (a b c : Nat) (h : a+b+c≤6) :
    enough «rav-hama-b-gurya» a b c ↔ a=b ∧ b=c ∧ c=2 := by
  simp [enough]; omega

theorem concentration (n : Nat) (h : n≥6) :
    enough «rav-hama-b-gurya» 2 2 (n-4) ∧ ¬ enough «rav-hama-b-gurya» 1 2 (n-3) := by
  simp [enough] <;> omega

end Talmud.CourtyardReserve
