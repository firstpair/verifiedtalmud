import VerifiedTalmud.Catalog
/-! 38b:2. The flags record whether a Jew performed the first and the final stage. This is the premise of Rav Naḥman bar Yitzḥak’s inference. The a fortiori argument extends permission to completion by a Jew regardless of who began. -/
namespace Talmud.CookingFinishedByEither
open Catalog

def words : List String := ["איבעיא", "להו", "הניח", "עובד", "כוכבים", "והפך", "ישראל", "מהו", "אמר", "רב", "נחמן", "בר", "יצחק", "ק\"ו", "גמרו", "ביד", "עובד", "כוכבים", "מותר", "גמרו", "ביד", "ישראל", "לא", "כ\"ש"]

abbrev permitted (jewBegins jewFinishes : Bool) := jewBegins || jewFinishes

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 10).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 14).take 5 = ["גמרו", "ביד", "עובד", "כוכבים", "מותר"]) ∧
    (permitted true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 2).take 6 = ["הניח", "עובד", "כוכבים", "והפך", "ישראל", "מהו"] ∧
     (words.drop 19).take 4 = ["גמרו", "ביד", "ישראל", "לא"]) ∧
    (permitted s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CookingFinishedByEither
