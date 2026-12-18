import VerifiedTalmud.Catalog
/-! 10a:19. Rav Huna’s addition in the aligned exchange extends the communal pattern to individuals. Number days from the first Monday as day one. Filter only the three proposed dates for this interruption. No replacement date or other interruption is inferred. -/
namespace Talmud.IndividualsBeginWithTheCommunitySchedule
open Catalog

def words : List String := ["מהו", "דתימא", "הני", "מילי", "צבור", "אבל", "יחיד", "לא", "קמשמע", "לן", "תניא", "נמי", "הכי", "כשהתחילו", "היחידים", "להתענות", "מתענין", "שני", "וחמישי", "ושני", "ומפסיקין", "בראשי", "חדשים"]

abbrev schedule1604 (newMoon : Nat → Bool) := [1,4,8].filter (fun d => !(newMoon d))
def inPassage (p : Person) : Bool := [«rav-huna»].contains p

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 10 = ["מהו", "דתימא", "הני", "מילי", "צבור", "אבל", "יחיד", "לא", "קמשמע", "לן"] ∧
     (words.drop 16).take 4 = ["מתענין", "שני", "וחמישי", "ושני"]) ∧
    (schedule1604 (fun _ => false) = [1,4,8]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 20).take 3 = ["ומפסיקין", "בראשי", "חדשים"]) ∧
    (schedule1604 (fun d => d == 4) = [1,8]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndividualsBeginWithTheCommunitySchedule
