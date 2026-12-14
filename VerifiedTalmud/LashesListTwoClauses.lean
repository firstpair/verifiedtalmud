import VerifiedTalmud.Catalog
/-! 13a:11–12. The flags record eating and performing labor. Either act alone places a person in the list of those who are lashed. A true flag marks food that was redeemed. The clause names only what was not redeemed. -/
namespace Talmud.LashesListTwoClauses
open Catalog

def paragraph11 : List String := ["והשוחט", "ומעלה", "בחוץ", "והאוכל", "חמץ", "בפסח", "והאוכל", "והעושה", "מלאכה", "ביום", "הכפורים", "והמפטם", "את", "השמן", "והמפטם", "את", "הקטורת", "והסך", "בשמן", "המשחה", "והאוכל", "נבילות", "וטריפות", "שקצים", "ורמשים"]
def paragraph12 : List String := ["אכל", "טבל", "ומעשר", "ראשון", "שלא", "נטלה", "תרומתו", "ומעשר", "שני", "והקדש", "שלא", "נפדו"]

def words : List String := paragraph11 ++ paragraph12
abbrev atonementLashes (ate worked : Bool) := ate || worked
abbrev stillForbidden (redeemed : Bool) := !redeemed

theorem textualCase (a w : Bool) :
    ((words.drop 6).take 5 = ["והאוכל", "והעושה", "מלאכה", "ביום", "הכפורים"]) ∧
    (atonementLashes a w = false ↔ a = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

theorem consequence (r : Bool) :
    ((words.drop 32).take 5 = ["ומעשר", "שני", "והקדש", "שלא", "נפדו"]) ∧
    (stillForbidden r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LashesListTwoClauses
