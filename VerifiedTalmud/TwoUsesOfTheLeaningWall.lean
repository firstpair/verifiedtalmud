import VerifiedTalmud.Catalog
/-! 7a:6–7. Both readings allow rebuilding in danger. The example cannot decide whether protection alone also suffices. The second report asks whether danger is necessary. Compare that restrictive reading with Rav Ḥisda’s protection ground for a courtyard. -/
namespace Talmud.TwoUsesOfTheLeaningWall
open Catalog

def paragraph6 : List String := ["לימא", "מסייע", "ליה", "כותל", "הגוחה", "לרשות", "הרבים", "סותר", "ובונה", "כדרכו", "מפני", "הסכנה", "התם", "כדקתני", "טעמא", "מפני", "הסכנה"]
def paragraph7 : List String := ["ואיכא", "דאמרי", "תא", "שמע", "כותל", "הגוחה", "לרה\"ר", "סותר", "ובונה", "כדרכו", "מפני", "הסכנה", "מפני", "הסכנה", "אין", "שלא", "מפני", "הסכנה", "לא", "לימא", "תיהוי", "תיובתיה", "דרב", "חסדא"]

def words : List String := paragraph6 ++ paragraph7
abbrev rebuild157 (danger protection : Bool) := danger || protection

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 39).take 2 = ["דרב", "חסדא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["לימא", "מסייע", "ליה"] ∧
     (words.drop 12).take 5 = ["התם", "כדקתני", "טעמא", "מפני", "הסכנה"]) ∧
    (rebuild157 true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 29).take 7 = ["מפני", "הסכנה", "אין", "שלא", "מפני", "הסכנה", "לא"] ∧
     (words.drop 36).take 5 = ["לימא", "תיהוי", "תיובתיה", "דרב", "חסדא"]) ∧
    (rebuild157 d true ≠ rebuild157 d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoUsesOfTheLeaningWall
