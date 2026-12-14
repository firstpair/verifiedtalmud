import VerifiedTalmud.Catalog
/-! 73b:7–8. The first flag marks water that seemed ankle-deep for the bird, the second turbulent water. A Divine Voice said a carpenter’s axe had fallen there seven years before and not reached the bottom, because the water was turbulent; Rav Ashi names the bird ziz sadai. Asked whether we shall have a portion of them in the World-to-Come, one goose raised a wing and one a leg: two signs of yes. Rabbi Elazar, taken as Rabbi Elazar ben Pedat, said Israel will be held to account for their suffering. -/
namespace Talmud.AxeThatNeverReachedTheBottom
open Catalog

def paragraph7 : List String := ["ואמר", "רבה", "בר", "בר", "חנה", "זימנא", "חדא", "הוה", "אזלינן", "בספינתא", "וחזינן", "ההוא", "ציפרא", "דקאים", "עד", "קרצוליה", "במיא", "ורישיה", "ברקיע", "ואמרינן", "ליכא", "מיא", "ובעינן", "לחות", "לאקורי", "נפשין", "ונפק", "בת", "קלא", "ואמר", "לן", "לא", "תיחותו", "הכא", "דנפלת", "ליה", "חציצא", "לבר", "נגרא", "הא", "שב", "שני", "ולא", "קא", "מטיא", "אארעא", "ולאו", "משום", "דנפישי", "מיא", "אלא", "משום", "דרדפי", "מיא", "אמר", "רב", "אשי", "ההוא", "זיז", "שדי", "הוא", "דכתיב", "(תהלים", "נ,", "יא)", "וזיז", "שדי", "עמדי"]
def paragraph8 : List String := ["ואמר", "רבה", "בר", "בר", "חנה", "זימנא", "חדא", "הוה", "קא", "אזלינן", "במדברא", "וחזינן", "הנהו", "אווזי", "דשמטי", "גדפייהו", "משמנייהו", "וקא", "נגדי", "נחלי", "דמשחא", "מתותייהו", "אמינא", "להו", "אית", "לן", "בגוייכו", "חלקא", "לעלמא", "דאתי", "חדא", "דלי", "גדפא", "וחדא", "דלי", "אטמא", "כי", "אתאי", "לקמיה", "דרבי", "אלעזר", "אמר", "לי", "עתידין", "ישראל", "ליתן", "עליהן", "את", "הדין"]

def words : List String := paragraph7 ++ paragraph8
abbrev safeToBathe (ankleDeep turbulent : Bool) := ankleDeep && !turbulent
abbrev geeseAnswer : List String := ["wing", "leg"]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rav-ashi» then decide ((words.drop 54).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 107).take 2 = ["דרבי", "אלעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 31).take 3 = ["לא", "תיחותו", "הכא"]) ∧
    (safeToBathe true true = false ∧ safeToBathe false t = false ∧ safeToBathe true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 98).take 6 = ["חדא", "דלי", "גדפא", "וחדא", "דלי", "אטמא"]) ∧
    (geeseAnswer.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AxeThatNeverReachedTheBottom
