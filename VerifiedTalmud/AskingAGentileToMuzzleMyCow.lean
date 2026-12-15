import VerifiedTalmud.Catalog
/-! 90a:14–16. The flags mark that a Jew does the threshing and that the cow is muzzled. The baraita says a gentile threshing with a Jew’s cow does not violate the prohibition, while a Jew threshing with a gentile’s cow does. The Gemara brings a further proof from an inquiry sent to Shmuel’s father; the rule of the baraita stands either way: the Torah prohibition binds the Jew who threshes with a muzzled animal, whoever owns the cow. -/
namespace Talmud.AskingAGentileToMuzzleMyCow
open Catalog

def paragraph14 : List String := ["איבעיא", "להו", "מהו", "שיאמר", "אדם", "לנכרי", "חסום", "פרתי", "ודוש", "בה", "מי", "אמרינן", "כי", "אמרינן", "אמירה", "לנכרי", "שבות", "הני", "מילי", "לענין", "שבת", "דאיסור", "סקילה", "אבל", "חסימה", "דאיסור", "לאו", "לא", "או", "דלמא", "לא", "שנא"]
def paragraph15 : List String := ["ת\"ש", "נכרי", "הדש", "בפרתו", "של", "ישראל", "אינו", "עובר", "משום", "בל", "תחסום", "מעבר", "הוא", "דלא", "עבר", "הא", "איסורא", "איכא", "בדין", "הוא", "דאיסורא", "נמי", "ליכא", "ואיידי", "דתנא", "סיפא", "דישראל", "הדש", "בפרתו", "של", "נכרי", "עובר", "תנא", "רישא", "אינו", "עובר"]
def paragraph16 : List String := ["תא", "שמע", "דשלחו", "ליה", "לאבוה", "דשמואל", "הלין", "תורי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev torahViolation (jewThreshes muzzled : Bool) : Bool := jewThreshes && muzzled

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 72).take 1 = ["לאבוה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 33).take 10 = ["נכרי", "הדש", "בפרתו", "של", "ישראל", "אינו", "עובר", "משום", "בל", "תחסום"]) ∧
    (torahViolation false c = false ∧ torahViolation true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 70).take 6 = ["דשלחו", "ליה", "לאבוה", "דשמואל", "הלין", "תורי"]) ∧
    (torahViolation true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AskingAGentileToMuzzleMyCow
