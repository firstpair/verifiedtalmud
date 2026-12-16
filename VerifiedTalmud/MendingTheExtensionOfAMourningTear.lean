import VerifiedTalmud.Catalog
/-! 26b:6–7. The upper part was torn for the father. The lower extension for the son is the mendable portion. The original tear remains upper, but the parental tear is now lower. Each portion changes status. -/
namespace Talmud.MendingTheExtensionOfAMourningTear
open Catalog

def paragraph6 : List String := ["ת\"ר", "אמרו", "לו", "מת", "אביו", "וקרע", "מת", "בנו", "והוסיף", "תחתון", "מתאחה", "עליון", "אינו", "מתאחה"]
def paragraph7 : List String := ["מת", "בנו", "וקרע", "מת", "אביו", "והוסיף", "עליון", "מתאחה", "תחתון", "אינו", "מתאחה"]

def words : List String := paragraph6 ++ paragraph7
abbrev mend135 (fatherFirst upper : Bool) := fatherFirst != upper

theorem textualCase  :
    ((words.drop 3).take 6 = ["מת", "אביו", "וקרע", "מת", "בנו", "והוסיף"] ∧
     (words.drop 9).take 5 = ["תחתון", "מתאחה", "עליון", "אינו", "מתאחה"]) ∧
    (mend135 true false = true ∧ mend135 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    ((words.drop 14).take 6 = ["מת", "בנו", "וקרע", "מת", "אביו", "והוסיף"] ∧
     (words.drop 20).take 5 = ["עליון", "מתאחה", "תחתון", "אינו", "מתאחה"]) ∧
    (mend135 false u = !mend135 true u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.MendingTheExtensionOfAMourningTear
