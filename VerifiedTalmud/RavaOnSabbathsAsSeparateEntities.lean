import VerifiedTalmud.Catalog
/-! 17a:14. The person knows it is Shabbat but errs about the labor. With one initial Shabbat and four more, grouping by separate days gives five units rather than one. The edition compares separate persons with separate Sabbaths. A difference arises exactly when there is another day. The question remains open here. -/
namespace Talmud.RavaOnSabbathsAsSeparateEntities
open Catalog

def words : List String := ["אלא", "לרבא", "דאמר", "זדון", "שבת", "ושגגת", "מלאכות", "הוא", "דבעי", "מיניה", "דשבתות", "אי", "כגופין", "דמיין", "ואי", "לא", "ליתני", "נדות"]

abbrev units (distinctDays : Bool) (additional : Nat) := if distinctDays then additional + 1 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["זדון", "שבת", "ושגגת", "מלאכות"] ∧
     (words.drop 10).take 4 = ["דשבתות", "אי", "כגופין", "דמיין"]) ∧
    (units true 4 = 5 ∧ units false 4 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["ואי", "לא", "ליתני", "נדות"]) ∧
    (units true n ≠ units false n ↔ n > 0) := by
  refine ⟨by decide, ?_⟩
  simp only [units,if_true,if_false,Bool.false_eq_true]; omega

end Talmud.RavaOnSabbathsAsSeparateEntities
