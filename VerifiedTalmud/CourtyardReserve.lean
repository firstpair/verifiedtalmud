import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 60a:16. Rav Ḥama bar Gurya reports Rav following Rabbi Shimon, against the corrected one-house reading of Rabbi Yitzḥak.
MODEL: Three candidate courtyards, with two houses in each as supplied by the English gloss on Rabbi Shimon. Empty slots are allowed in the model.
-/
namespace Talmud.CourtyardReserve
open Catalog

def enough (v : Person) (a b c : Nat) :=
  v=«rav-hama-b-gurya» ∧ 2≤a ∧ 2≤b ∧ 2≤c

def attribution16 : List String := ["ר\"ש", "אומר", "ג'", "חצירות", "וכו':", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "הלכה", "כר\"ש", "רבי", "יצחק", "אמר", "אפי'", "בית", "אחד", "וחצר", "אחת", "חצר", "אחת", "ס\"ד", "אלא", "אימא", "בית", "אחד", "בחצר", "אחת"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution16.drop 0).take 2 = ["ר\"ש", "אומר"]) else
  if p = «rav» then decide ((attribution16.drop 10).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rabbi-yitzhak» then decide ((attribution16.drop 14).take 2 = ["רבי", "יצחק"]) else
  false

theorem exactSix (a b c : Nat) (h : a+b+c≤6) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (enough «rav-hama-b-gurya» a b c ↔ a=b ∧ b=c ∧ c=2) := by
  refine ⟨by decide, ?_⟩
  simp [enough]; omega

theorem concentration (n : Nat) (h : n≥6) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (enough «rav-hama-b-gurya» 2 2 (n-4) ∧ ¬ enough «rav-hama-b-gurya» 1 2 (n-3)) := by
  refine ⟨by decide, ?_⟩
  simp [enough] <;> omega

end Talmud.CourtyardReserve
