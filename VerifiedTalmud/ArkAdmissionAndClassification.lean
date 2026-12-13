import VerifiedTalmud.Catalog
/-! 116a:10. Rav Ḥisda’s account classifies by admission to the ark. For each result exactly one of the two opposing classifications is compatible with the account. Two classifications consistent with this test agree exactly when the corresponding admission results agree. -/
namespace Talmud.ArkAdmissionAndClassification
open Catalog

def words : List String := ["מנא", "הוו", "ידעי", "כדרב", "חסדא", "דאמר", "רב", "חסדא", "העבירן", "לפני", "התיבה", "כל", "שהתיבה", "קולטתן", "בידוע", "שהוא", "טהור", "אין", "התיבה", "קולטתן", "בידוע", "שהן", "טמאין"]

def consistent (admitted clean : Bool) := admitted == clean

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 6 = ["כל", "שהתיבה", "קולטתן", "בידוע", "שהוא", "טהור"] ∧
     (words.drop 17).take 6 = ["אין", "התיבה", "קולטתן", "בידוע", "שהן", "טמאין"]) ∧
    (consistent a c ≠ consistent a (!c)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (a b c d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 3 = ["העבירן", "לפני", "התיבה"] ∧
     (words.drop 14).take 3 = ["בידוע", "שהוא", "טהור"] ∧
     (words.drop 20).take 3 = ["בידוע", "שהן", "טמאין"]) ∧
    (consistent a c = true → consistent b d = true → (c = d ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.ArkAdmissionAndClassification
