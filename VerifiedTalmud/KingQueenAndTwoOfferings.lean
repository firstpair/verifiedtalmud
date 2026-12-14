import VerifiedTalmud.Catalog
/-! 88b:9–10. They slaughtered two where one was needed. The first argument marks the king and queen; the number marks the first or second offering. The ruling is cited by abbreviation in the name of Rabban Gamliel. -/
namespace Talmud.KingQueenAndTwoOfferings
open Catalog

def paragraph9 : List String := ["והתניא", "אין", "נמנין", "על", "שני", "פסחים", "כאחד", "ומעשה", "במלך", "ומלכה", "שאמרו", "לעבדיהם", "צאו", "ושחטו", "עלינו", "את", "הפסח", "ויצאו", "ושחטו", "עליהן", "שני", "פסחים", "באו", "ושאלו", "את", "המלך", "אמר", "להם", "לכו", "ושאלו", "את", "המלכה", "באו", "ושאלו", "מן", "המלכה", "אמרה", "להם", "לכו", "ושאלו", "את", "ר\"ג"]
def paragraph10 : List String := ["באו", "ושאלו", "את", "ר\"ג", "אמר", "להם", "מלכה", "ומלך", "דדעתן", "קלה", "עליהן", "יאכלו", "מן", "הראשון", "אנן", "לא", "נאכל", "לא", "מן", "הראשון", "ולא", "מן", "השני"]

def words : List String := paragraph9 ++ paragraph10
abbrev eats (royal : Bool) (which : Nat) : Bool := royal && which == 1

theorem textualCase (n : Nat) :
    ((words.drop 17).take 5 = ["ויצאו", "ושחטו", "עליהן", "שני", "פסחים"]) ∧
    (n = 2 → n - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    ((words.drop 53).take 12 = ["יאכלו", "מן", "הראשון", "אנן", "לא", "נאכל", "לא", "מן", "הראשון", "ולא", "מן", "השני"]) ∧
    (eats true 1 = true ∧ eats true 2 = false ∧ eats false 1 = false ∧ eats false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KingQueenAndTwoOfferings
