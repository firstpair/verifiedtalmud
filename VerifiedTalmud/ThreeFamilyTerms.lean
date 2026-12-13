import VerifiedTalmud.Catalog
/-! 26b:8. Extract the two coordinated lists in Rabbi Yoḥanan’s report in Rabbi Yishmael’s name. Count combinations in the text. -/
namespace Talmud.ThreeFamilyTerms
open Catalog

def words : List String := ["דאמר", "רבי", "יוחנן", "משום", "רבי", "ישמעאל", "מנין", "לעובד", "כוכבים", "ועבד", "שבאו", "על", "הכהנת", "ועל", "הלוייה", "ועל", "בת", "ישראל", "שפסלוה"]

def groups (p q : Person) : List (List String) :=
  if p = «rabbi-yochanan-b-napacha» ∧ q = «rabbi-yishmael-b-elisha» then [(words.drop 12).take 1,(words.drop 14).take 1,(words.drop 16).take 2] else []
def subjects := [(words.drop 7).take 2,(words.drop 9).take 1]
def combinations (p q : Person) := subjects.flatMap (fun a => (groups p q).map (fun g => (a,g)))
theorem wordsUsed : groups «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha» = [["הכהנת"],["הלוייה"],["בת","ישראל"]] ∧
    subjects = [["לעובד","כוכבים"],["ועבד"]] := by decide
theorem coverage : (combinations «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha»).length = 6 ∧ (combinations «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha»).Nodup := by decide
theorem each (a g : List String) :
    (a,g) ∈ combinations «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha» ↔ a ∈ subjects ∧ g ∈ groups «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha» := by
  simp [combinations]

end Talmud.ThreeFamilyTerms
