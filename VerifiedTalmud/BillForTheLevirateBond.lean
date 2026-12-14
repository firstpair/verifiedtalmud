import VerifiedTalmud.Catalog
/-! 52b:1–3. The flags record that the bond makes her like his betrothed and that levirate betrothal is needed first. The question is left standing. Rav Ḥananya, who asks the next question, is not linked. The flags record that levirate betrothal was made and that a bill of divorce was given for it. -/
namespace Talmud.BillForTheLevirateBond
open Catalog

def paragraph1 : List String := ["ולאשה", "בעלמא", "אין", "גט", "מפני", "שאין", "בידו", "לגרשה", "בעי", "רמי", "בר", "חמא", "ליבמתו", "מהו", "כיון", "דאגידא", "ביה", "כארוסתו", "דמיא", "או", "דלמא", "כיון", "דלא", "עבד", "בה", "מאמר", "לא", "תיקו"]
def paragraph2 : List String := ["בעי", "רב", "חנניה", "כתב", "גט", "לזיקתו", "ולא", "למאמרו", "למאמרו", "ולא", "לזיקתו", "מהו", "מאמר", "עילוי", "זיקה", "קא", "רמי", "והוה", "ליה", "כמגרש", "חצי", "אשה", "והמגרש", "חצי", "אשה", "לא", "עשה", "ולא", "כלום", "או", "דלמא", "האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי"]
def paragraph3 : List String := ["ותפשוט", "ליה", "מדרבא", "דאמר", "רבא", "נתן", "גט", "למאמרו", "הותרה", "צרתה", "לרבא", "פשיטא", "ליה", "לרב", "חנניה", "מיבעיא", "ליה", "מאי", "תיקו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev billStands (boundLikeBetrothed needsMaamar : Bool) := boundLikeBetrothed && !needsMaamar
abbrev rivalPermitted (maamarMade billForMaamar : Bool) := !maamarMade || billForMaamar

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 9).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 68).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (b n : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 5 = ["כיון", "דאגידא", "ביה", "כארוסתו", "דמיא"]) ∧
    (billStands b n = true ↔ b = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

theorem consequence (g : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 70).take 5 = ["נתן", "גט", "למאמרו", "הותרה", "צרתה"]) ∧
    (rivalPermitted true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BillForTheLevirateBond
