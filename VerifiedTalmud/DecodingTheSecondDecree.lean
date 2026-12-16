import VerifiedTalmud.Catalog
/-! 36b:18. Rav Naḥman bar Yitzḥak explains the euphemism. In the stated case the decree assigns the impurity even without observed discharge. The motive is to discourage familiarity leading to sexual contact. With no discharge the modeled status rests on the decree alone. -/
namespace Talmud.DecodingTheSecondDecree
open Catalog

def words : List String := ["מאי", "על", "ד\"א", "משום", "ד\"א", "אמר", "רב", "נחמן", "בר", "יצחק", "גזרו", "על", "תינוק", "עובד", "כוכבים", "שיטמא", "בזיבה", "שלא", "יהא", "תינוק", "ישראל", "רגיל", "אצלו", "במשכב", "זכור"]

abbrev decree176 (covered discharge : Bool) := covered || discharge

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 6).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 12 = ["אמר", "רב", "נחמן", "בר", "יצחק", "גזרו", "על", "תינוק", "עובד", "כוכבים", "שיטמא", "בזיבה"]) ∧
    (decree176 true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 17).take 8 = ["שלא", "יהא", "תינוק", "ישראל", "רגיל", "אצלו", "במשכב", "זכור"]) ∧
    (decree176 c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DecodingTheSecondDecree
