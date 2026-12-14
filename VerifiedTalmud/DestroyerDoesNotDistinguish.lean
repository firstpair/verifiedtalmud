import VerifiedTalmud.Catalog
/-! 60a:16–18. The first flag says the wicked are present in the world; the second that the calamity strikes the righteous first. Rabbi Yonatan teaches that calamity comes only when the wicked are present and then begins with the righteous. The first flag says permission has been given to the destroyer; the second says whether the person is righteous. Rav Yosef’s baraita says the destroyer then does not distinguish, so the second flag has no effect. -/
namespace Talmud.DestroyerDoesNotDistinguish
open Catalog

def paragraph16 : List String := ["אר\"ש", "בר", "נחמני", "א\"ר", "יונתן", "אין", "פורענות", "באה", "לעולם", "אלא", "בזמן", "שהרשעים", "בעולם", "ואינה", "מתחלת", "אלא", "מן", "הצדיקים", "תחלה", "שנאמר", "כי", "תצא", "אש", "ומצאה", "קוצים", "אימתי", "אש", "יוצאה", "בזמן", "שקוצים", "מצוין", "לה", "ואינה", "מתחלת", "אלא", "מן", "הצדיקים", "תחלה", "שנאמר", "ונאכל", "גדיש", "ואכל", "גדיש", "לא", "נאמר", "אלא", "ונאכל", "גדיש", "שנאכל", "גדיש", "כבר:"]
def paragraph17 : List String := ["תאני", "רב", "יוסף", "מאי", "דכתיב", "(שמות", "יב,", "כב)", "ואתם", "לא", "תצאו", "איש", "מפתח", "ביתו", "עד", "בקר", "כיון", "שניתן", "רשות", "למשחית", "אינו", "מבחין", "בין", "צדיקים", "לרשעים", "ולא", "עוד", "אלא", "שמתחיל", "מן", "הצדיקים", "תחלה", "שנאמר", "(יחזקאל", "כא,", "ח)", "והכרתי", "ממך", "צדיק", "ורשע"]
def paragraph18 : List String := ["בכי", "רב", "יוסף", "כולי", "האי", "נמי", "לאין", "דומין", "א\"ל", "אביי", "טיבותא", "הוא", "לגבייהו", "דכתיב", "(ישעיהו", "נז,", "א)", "כי", "מפני", "הרעה", "נאסף", "הצדיק"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev calamityBegins (wickedInWorld righteousStruck : Bool) : Bool := wickedInWorld && righteousStruck
abbrev destroyerStrikes (permissionGiven isRighteous : Bool) : Bool := permissionGiven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 0).take 3 = ["אר\"ש", "בר", "נחמני"]) else
  if p = «rabbi-yonatan-b-elazar» then decide ((words.drop 3).take 2 = ["א\"ר", "יונתן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 51).take 3 = ["תאני", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 100).take 2 = ["אביי", "טיבותא"]) else
  false

theorem textualCase (w r : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 8 = ["אין", "פורענות", "באה", "לעולם", "אלא", "בזמן", "שהרשעים", "בעולם"]) ∧
    (calamityBegins w r = true → w = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 71).take 5 = ["אינו", "מבחין", "בין", "צדיקים", "לרשעים"]) ∧
    (destroyerStrikes p true = destroyerStrikes p false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DestroyerDoesNotDistinguish
