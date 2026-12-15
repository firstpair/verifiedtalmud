import VerifiedTalmud.Catalog
/-! 5a:14–15. The flags mark that the speech involves a deed and that Scripture calls it a deed (“you shall do to him as he conspired to do”). Conspiring witnesses have no deed, but the Merciful One calls their testimony a deed, which suffices. The flags mark that a list is called primary categories and that it already names its subcategories. The tanna of the mishna leaves subcategories implicit, but for Rabbi Ḥiyya and Rabbi Oshaya, whose lists are longer, the Gemara asks what their subcategories are. -/
namespace Talmud.ActionByDecreeOfTheMercifulOne
open Catalog

def paragraph14 : List String := ["והא", "עדים", "זוממין", "דיבורא", "דלית", "ביה", "מעשה", "הוא", "וקתני", "התם", "אע\"ג", "דלית", "ביה", "מעשה", "רחמנא", "קרייה", "מעשה", "דכתיב", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "לעשות", "לאחיו"]
def paragraph15 : List String := ["בשלמא", "לתנא", "דידן", "תנא", "אבות", "מכלל", "דאיכא", "תולדות", "אלא", "לרבי", "חייא", "ורבי", "אושעיא", "אבות", "מכלל", "דאיכא", "תולדות", "תולדותיהן", "מאי", "ניהו"]

def words : List String := paragraph14 ++ paragraph15
abbrev countsAsAction (hasDeed calledDeed : Bool) : Bool := hasDeed || calledDeed
abbrev subcategoryQuestion (listsPrimaries impliesSecondaries : Bool) : Bool := listsPrimaries && !impliesSecondaries

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 36).take 2 = ["לרבי", "חייא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 38).take 2 = ["ורבי", "אושעיא"]) else
  false

theorem textualCase (d c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 10).take 7 = ["אע\"ג", "דלית", "ביה", "מעשה", "רחמנא", "קרייה", "מעשה"]) ∧
    (countsAsAction d c = true ↔ d = true ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 35).take 9 = ["אלא", "לרבי", "חייא", "ורבי", "אושעיא", "אבות", "מכלל", "דאיכא", "תולדות"]) ∧
    (subcategoryQuestion p s = true ↔ p = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.ActionByDecreeOfTheMercifulOne
