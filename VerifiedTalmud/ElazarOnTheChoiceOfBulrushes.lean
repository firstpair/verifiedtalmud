import VerifiedTalmud.Catalog
/-! 12a:20. Model Elazar’s explanation with two affordable materials. The cheaper bulrushes leave exactly the price difference in additional resources. Illustrate the refusal to take another’s property. With no further legitimate income the dearer purchase cannot leave the same balance. Matching it would require a positive addition. -/
namespace Talmud.ElazarOnTheChoiceOfBulrushes
open Catalog

def words : List String := ["(שמות", "ב,", "ג)", "ותקח", "לו", "תבת", "גמא", "מאי", "שנא", "גומא", "א\"ר", "אלעזר", "מיכן", "לצדיקים", "שממונם", "חביב", "עליהן", "יותר", "מגופן", "וכל", "כך", "למה", "לפי", "שאין", "פושטין", "ידיהן", "בגזל"]

abbrev retained142 (resources price : Nat) := resources - price

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 2 = ["א\"ר", "אלעזר"]) else
  false

theorem textualCase (cheap dear funds : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 4 = ["ותקח", "לו", "תבת", "גמא"] ∧
     (words.drop 7).take 5 = ["מאי", "שנא", "גומא", "א\"ר", "אלעזר"]) ∧
    (cheap < dear → dear ≤ funds → retained142 funds cheap = retained142 funds dear + (dear-cheap)) := by
  refine ⟨by decide, ?_⟩
  unfold retained142; omega

theorem consequence (cheap dear funds extra : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 8 = ["וכל", "כך", "למה", "לפי", "שאין", "פושטין", "ידיהן", "בגזל"]) ∧
    (cheap < dear → dear ≤ funds → retained142 funds dear + extra = retained142 funds cheap → 0 < extra) := by
  refine ⟨by decide, ?_⟩
  unfold retained142; omega

end Talmud.ElazarOnTheChoiceOfBulrushes
