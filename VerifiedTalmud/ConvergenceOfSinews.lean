import VerifiedTalmud.Catalog
/-! 76a:12–13. One entry for each reported view: off the bone, adjacent to the bone, and above the arkum. Rava son of Rabba bar Rav Huna, who reports the third, has no catalog entry. The first flag stands for the claim that the arkum itself is included, which Rabbi Abba tells them not to heed; the second for Rav Yehuda’s place where the butchers split the leg. -/
namespace Talmud.ConvergenceOfSinews
open Catalog

def paragraph12 : List String := ["ואלו", "הן", "צומת", "הגידין", "רבה", "אמר", "רב", "אשי", "דאגרמא", "ולבר", "רבה", "בר", "רב", "הונא", "אמר", "רב", "אשי", "דאגרמא", "ולגיו", "רבא", "בריה", "דרבה", "בר", "רב", "הונא", "אמר", "רב", "אסי", "דעילוי", "ערקומא"]
def paragraph13 : List String := ["יתיב", "ההוא", "מרבנן", "קמיה", "דר'", "אבא", "ויתיב", "וקאמר", "דערקומא", "גופה", "אמר", "ליה", "רבי", "אבא", "לא", "תציתו", "ליה", "הכי", "אמר", "רב", "יהודה", "היכא", "דפרעי", "טבחי", "והיינו", "רבא", "בריה", "דרבה", "בר", "רב", "הונא", "אמר", "רב", "אסי"]

def words : List String := paragraph12 ++ paragraph13
abbrev views : List String := ["דאגרמא ולבר","דאגרמא ולגיו","דעילוי ערקומא"]
abbrev accepted (arkumItself whereButchersSplit : Bool) := whereButchersSplit && !arkumItself

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 10).take 5 = ["רבה", "בר", "רב", "הונא", "אמר"]) else
  if p = «rabbi-abba» then decide ((words.drop 41).take 3 = ["ליה", "רבי", "אבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 48).take 4 = ["אמר", "רב", "יהודה", "היכא"]) else
  if p = «rav-assi» then decide ((words.drop 25).take 3 = ["אמר", "רב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 8).take 2 = ["דאגרמא", "ולבר"] ∧
     (words.drop 17).take 2 = ["דאגרמא", "ולגיו"] ∧
     (words.drop 28).take 2 = ["דעילוי", "ערקומא"]) ∧
    (views.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 44).take 3 = ["לא", "תציתו", "ליה"]) ∧
    (accepted true w = false ∧ (accepted false w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ConvergenceOfSinews
