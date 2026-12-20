import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoWaysOfAssentingToTestimony
/-! 32b:10, 32b:11, 32b:15. Treat liability for testimony about movables as common ground. If she has seized movable property, accepting or rejecting the rule about land yields the same answer. In the discussion contrasting Rav Ḥisda’s reading of Rabbi Yosei HaGelili with Rabbi Yoḥanan, assume retraction within a short window counts as continuous speech. Express the deadline relative to the original statement. The objection presupposes a currently effective second pair. A change in eligibility after the first refusal alters the counterfactual test but leaves the first refusal assessed at its own time. -/
namespace Talmud.WhenTheDenialCostsTestimony
open Catalog

def paragraph10 : List String := ["שמע", "מינה", "משביע", "עדי", "קרקע", "חייב", "דלמא", "דתפישא", "מטלטלי:"]
def paragraph11 : List String := ["כפר", "אחד", "והודה", "אחד", "כו':", "השתא", "בזה", "אחר", "זה", "דתרוייהו", "קא", "כפרי", "אמרת", "הראשון", "חייב", "והשני", "פטור", "כפר", "אחד", "והודה", "אחד", "מיבעיא"]
def paragraph15 : List String := ["היו", "שתי", "כיתי", "עדים", "כפרה", "הראשונה", "ואח\"כ", "כפרה", "השניה:", "בשלמא", "שניה", "תתחייב", "דכפרה", "לה", "ראשונה", "אלא", "ראשונה", "אמאי"]
def context32bp7 : List String := ["אמר", "רב", "פפא", "הכל", "מודים", "בעד", "מיתה", "שהוא", "חייב", "והכל", "מודים", "בעד", "מיתה", "שהוא", "פטור"]
def context32bp13 : List String := ["בשלמא", "לרב", "חסדא", "דמוקי", "לה", "לההוא", "כרבי", "יוסי", "הגלילי", "רישא", "אפשר", "לצמצם", "וסיפא", "איצטריך", "לאשמועינן", "דתוך", "כדי", "דיבור", "כדיבור", "דמי", "אלא", "לרבי", "יוחנן", "רישא", "תוך", "כדי", "דיבור", "סיפא", "תוך", "כדי", "דיבור", "תרתי", "למה", "לי"]
def context32bp12 : List String := ["לא", "צריכא", "כגון", "שכפרו", "שניהן", "וחזר", "אחד", "מהן", "והודה", "בתוך", "כדי", "דיבור", "והא", "קא", "משמע", "לן", "דתוך", "כדי", "דיבור", "כדיבור", "דמי"]
def context33ap1 : List String := ["הא", "קיימא", "שניה"]
def context33ap2 : List String := ["אמר", "רבינא", "הכא", "במאי", "עסקינן", "כגון", "שהיתה", "שניה", "בשעת", "כפירת", "ראשונה", "קרובין", "בנשותיהן", "ונשותיהן", "גוססות", "מהו", "דתימא", "רוב", "גוססים", "למיתה", "קמ\"ל", "(השתא", "מיהא", "לא", "שכיב):"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph15

open TwoWaysOfAssentingToTestimony
def loss (eligible alternative : Bool) := liveRefusal eligible (!alternative)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context32bp7.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-chisda» then decide ((context32bp13.drop 1).take 2 = ["לרב", "חסדא"]) else
  if p = «rabbi-yose-hagelili» then decide ((context32bp13.drop 6).take 3 = ["כרבי", "יוסי", "הגלילי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context32bp13.drop 21).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem movableProperty (land seized : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["שמע", "מינה", "משביע", "עדי", "קרקע", "חייב"] ∧
     (words.drop 6).take 3 = ["דלמא", "דתפישא", "מטלטלי:"]) ∧
    ((land || seized) ≠ (!land || seized) ↔ seized = false) := by
  refine ⟨by decide, ?_⟩
  cases land <;> cases seized <;> decide

theorem withdrawalWindow (a b window : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context32bp12.drop 5).take 7 = ["וחזר", "אחד", "מהן", "והודה", "בתוך", "כדי", "דיבור"] ∧
     (words.drop 22).take 4 = ["הראשון", "חייב", "והשני", "פטור"] ∧
     (words.drop 26).take 5 = ["כפר", "אחד", "והודה", "אחד", "מיבעיא"]) ∧
    (a ≤ b → (b-a ≤ window ↔ b ≤ a+window)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem availableNow (now later : Bool) :
    ((context33ap1.drop 0).take 3 = ["הא", "קיימא", "שניה"] ∧
     (context33ap2.drop 11).take 2 = ["קרובין", "בנשותיהן"] ∧
     (words.drop 40).take 9 = ["בשלמא", "שניה", "תתחייב", "דכפרה", "לה", "ראשונה", "אלא", "ראשונה", "אמאי"]) ∧
    (loss true now ≠ loss true later ↔ now ≠ later) := by
  refine ⟨by decide, ?_⟩
  cases now <;> cases later <;> decide

end Talmud.WhenTheDenialCostsTestimony
