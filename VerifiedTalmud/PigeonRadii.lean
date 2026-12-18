import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 83a:9-10. Abaye distinguishes satiation within fifty cubits from longer flight.
MODEL: Use the English eight-thousand-cubit conversion of thirty ris for the ordinary case. Exclude the later qualifications about intervening settlements.
-/
namespace Talmud.PigeonRadii
open Catalog

def test (v : Person) (d : Nat) (flight : Prop) [Decidable flight] := v=«abaye» ∧ (if flight then 8000 else 50)≤d

def attribution10 : List String := ["ומישט", "שלשים", "ריס", "ותו", "לא", "והתניא", "בישוב", "אפילו", "מאה", "מיל", "לא", "יפרוס", "רב", "יוסף", "אמר", "בישוב", "כרמים", "רבה", "אמר", "בישוב", "שובכין"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution10.drop 12).take 2 = ["רב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution10.drop 17).take 2 = ["רבה", "אמר"]) else
  false

theorem zone (d : Nat) :
    (participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    ((test «abaye» d False ∧ ¬test «abaye» d True) ↔ 50≤d ∧ d<8000) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem combined (a b : Nat) (_h : ¬test «abaye» a True) (_k : ¬test «abaye» b True) :
    (participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    (test «abaye» (a+b) True ↔ 8000-a≤b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.PigeonRadii
