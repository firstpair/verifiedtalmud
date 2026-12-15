import VerifiedTalmud.Catalog
/-! 52b:21–22. One pulls toward himself and the other pulls toward himself: one person on each of two sides, two in all. The flags mark that the man is an adult (“a man”, excluding a minor) and that the woman is the wife of an adult (excluding the wife of a minor). Both are needed. -/
namespace Talmud.StrangulationAndTheExcludedMinor
open Catalog

def paragraph21 : List String := ["מתני׳", "מצות", "הנחנקין", "היו", "משקעין", "אותו", "בזבל", "עד", "ארכובותיו", "ונותן", "סודר", "קשה", "לתוך", "הרכה", "וכורך", "על", "צוארו", "זה", "מושך", "אצלו", "וזה", "מושך", "אצלו", "עד", "שנפשו", "יוצאת:"]
def paragraph22 : List String := ["גמ׳", "תנו", "רבנן", "(ויקרא", "כ,", "י)", "איש", "פרט", "לקטן", "(ויקרא", "כ,", "י)", "אשר", "ינאף", "את", "אשת", "איש", "פרט", "לאשת", "קטן", "(ויקרא", "כ,", "י)", "אשת", "רעהו", "פרט", "לאשת", "אחרים"]

def words : List String := paragraph21 ++ paragraph22
abbrev executioners (perSide : Nat) : Nat := 2 * perSide
abbrev liableForAdultery (adult marriedToAdult : Bool) : Bool := adult && marriedToAdult

theorem textualCase (n : Nat) :
    ((words.drop 17).take 6 = ["זה", "מושך", "אצלו", "וזה", "מושך", "אצלו"]) ∧
    (n = 1 → executioners n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold executioners
  omega

theorem consequence (a m : Bool) :
    ((words.drop 32).take 3 = ["איש", "פרט", "לקטן"]) ∧
    (liableForAdultery a m = true ↔ a = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.StrangulationAndTheExcludedMinor
