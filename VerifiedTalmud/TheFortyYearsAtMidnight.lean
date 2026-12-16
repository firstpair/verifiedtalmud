import VerifiedTalmud.Catalog
/-! 72a:4. Encode each of the forty years by its zero-based offset plus one. The text makes no assumption about a uniform number of days per year. At an arbitrary midnight in year forty, absence of a missed occurrence entails the north wind. The passage connects the recurring hour with divine favor. -/
namespace Talmud.TheFortyYearsAtMidnight
open Catalog

def words : List String := ["ת\"ר", "כל", "אותן", "ארבעים", "שנה", "שהיו", "ישראל", "במדבר", "לא", "היה", "יום", "שלא", "נשבה", "בו", "רוח", "צפונית", "בחצי", "הלילה", "שנא'", "(שמות", "יב,", "כט)", "ויהי", "בחצי", "הלילה", "וה'", "הכה", "כל", "בכור", "וגו'", "מאי", "תלמודא", "הא", "קמ\"ל", "דעת", "רצון", "מילתא", "היא"]

abbrev covered153 (year : Nat) := 1 ≤ year ∧ year ≤ 40
abbrev missed153 (y : Nat) (north : Bool) := covered153 y ∧ north = false

theorem textualCase (n : Nat) :
    ((words.drop 1).take 7 = ["כל", "אותן", "ארבעים", "שנה", "שהיו", "ישראל", "במדבר"]) ∧
    (covered153 (n+1) ↔ n < 40) := by
  refine ⟨by decide, ?_⟩
  unfold covered153
  omega

theorem consequence (w : Bool) :
    ((words.drop 8).take 10 = ["לא", "היה", "יום", "שלא", "נשבה", "בו", "רוח", "צפונית", "בחצי", "הלילה"] ∧
     (words.drop 34).take 4 = ["דעת", "רצון", "מילתא", "היא"]) ∧
    (¬ missed153 40 w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheFortyYearsAtMidnight
