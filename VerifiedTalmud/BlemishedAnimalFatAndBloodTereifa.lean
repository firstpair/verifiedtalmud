import VerifiedTalmud.Catalog
/-! 5b:7–8. Items coded 1 blemished animal, 2 fat and blood, 3 tereifa; the verse excludes the tereifa. A blemished animal is permitted to a layman but barred from the altar; fat and blood are the reverse, so being forbidden to a layman does not imply being barred above. -/
namespace Talmud.BlemishedAnimalFatAndBloodTereifa
open Catalog

def paragraph7 : List String := ["ת\"ר", "כשהוא", "אומר", "(ויקרא", "א,", "ב)", "מן", "הבקר", "למטה", "שאין", "ת\"ל", "אלא", "להוציא", "את", "הטרפה"]
def paragraph8 : List String := ["והלא", "דין", "הוא", "ומה", "בעל", "מום", "שמותרת", "להדיוט", "אסורה", "לגבוה", "טריפה", "שאסורה", "להדיוט", "אין", "דין", "שאסורה", "לגבוה", "חלב", "ודם", "יוכיחו", "שאסורין", "להדיוט", "ומותרין", "לגבוה"]

def words : List String := paragraph7 ++ paragraph8
abbrev layPermitted (k : Nat) : Bool := k == 1
abbrev altarPermitted (k : Nat) : Bool := k == 2

theorem textualCase  :
    ((words.drop 12).take 3 = ["להוציא", "את", "הטרפה"]) ∧
    (altarPermitted 3 = false ∧ layPermitted 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 7 = ["חלב", "ודם", "יוכיחו", "שאסורין", "להדיוט", "ומותרין", "לגבוה"]) ∧
    (layPermitted 1 = true ∧ altarPermitted 1 = false ∧ layPermitted 2 = false ∧ altarPermitted 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedAnimalFatAndBloodTereifa
