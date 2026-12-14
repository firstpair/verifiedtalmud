import VerifiedTalmud.Catalog
/-! 63b:16–18. The first flag says a child was passed into the fire, the second that he was protected. An unprotected child passed through the fire is burned; one never passed through is not. His father, unnamed here, sought to do the same to him, but his mother anointed him with salamander blood. A shielded child is not burned whether or not he is passed through the fire. -/
namespace Talmud.SalamanderSavedHezekiah
open Catalog

def paragraph16 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "(מלכים", "ב", "יז,", "ל)", "ואנשי", "בבל", "עשו", "את", "סכות", "בנות", "ומאי", "ניהו", "תרנגולת", "(מלכים", "ב", "יז,", "ל)", "ואנשי", "כות", "עשו", "את", "נרגל", "ומאי", "ניהו", "תרנגול", "(מלכים", "ב", "יז,", "ל)", "ואנשי", "חמת", "עשו", "את", "אשימה", "ומאי", "ניהו", "ברחא", "קרחא", "(מלכים", "ב", "יז,", "לא)", "והעוים", "עשו", "(את)", "נבחן", "ואת", "תרתק", "ומאי", "ניהו", "כלב", "וחמור"]
def paragraph17 : List String := ["(מלכים", "ב", "יז,", "לא)", "והספרוים", "שורפים", "את", "בניהם", "(ואת", "בנותיהם)", "באש", "לאדרמלך", "וענמלך", "אלהי", "ספרוים", "ומאי", "ניהו", "הפרד", "והסוס", "אדרמלך", "דאדר", "ליה", "למריה", "בטעינה", "וענמלך", "דעני", "ליה", "למריה", "בקרבא"]
def paragraph18 : List String := ["אף", "חזקיה", "מלך", "יהודה", "ביקש", "אביו", "לעשות", "לו", "כן", "אלא", "שסכתו", "אמו", "סלמנדרא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev burned (passedThrough shielded : Bool) : Bool := passedThrough && !shielded

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «hezekiah» then decide ((words.drop 86).take 4 = ["אף", "חזקיה", "מלך", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 61).take 4 = ["והספרוים", "שורפים", "את", "בניהם"]) ∧
    (burned true false = true ∧ burned false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 95).take 4 = ["אלא", "שסכתו", "אמו", "סלמנדרא"]) ∧
    (burned p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SalamanderSavedHezekiah
