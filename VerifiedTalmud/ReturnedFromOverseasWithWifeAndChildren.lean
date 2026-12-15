import VerifiedTalmud.Catalog
/-! 79b:10–11. The mishna: if he left with his wife and returns with her and the children, he needs proof neither for her nor for the children. The first flag marks a marriage contracted before leaving, the second that the wife is alive, the third whether proof for the wife or for the children is meant. If he married overseas and says she died and these are her children, he must bring proof both for the woman and for the children. -/
namespace Talmud.ReturnedFromOverseasWithWifeAndChildren
open Catalog

def paragraph10 : List String := ["מתני׳", "מי", "שיצא", "הוא", "ואשתו", "למד\"ה", "ובא", "הוא", "ואשתו", "ובניו", "ואמר", "אשה", "שיצאת", "עמי", "למדינת", "הים", "הרי", "היא", "זו", "ואלו", "בניה", "אין", "צריך", "להביא", "ראיה", "לא", "על", "האשה", "ולא", "על", "הבנים", "מתה", "ואלו", "בניה", "מביא", "ראיה", "על", "הבנים", "ואינו", "מביא", "ראיה", "על", "האשה"]
def paragraph11 : List String := ["אשה", "נשאתי", "במדינת", "הים", "הרי", "היא", "זו", "ואלו", "בניה", "מביא", "ראיה", "על", "האשה", "ואין", "צריך", "להביא", "ראיה", "על", "הבנים", "מתה", "ואלו", "בניה", "צריך", "להביא", "ראיה", "על", "האשה", "ועל", "הבנים"]

def words : List String := paragraph10 ++ paragraph11
abbrev proof (marriedHere wifeAlive forWife : Bool) : Bool := if forWife then !marriedHere else !wifeAlive

theorem textualCase (w : Bool) :
    ((words.drop 21).take 10 = ["אין", "צריך", "להביא", "ראיה", "לא", "על", "האשה", "ולא", "על", "הבנים"]) ∧
    (proof true true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 62).take 10 = ["מתה", "ואלו", "בניה", "צריך", "להביא", "ראיה", "על", "האשה", "ועל", "הבנים"]) ∧
    (proof false false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ReturnedFromOverseasWithWifeAndChildren
