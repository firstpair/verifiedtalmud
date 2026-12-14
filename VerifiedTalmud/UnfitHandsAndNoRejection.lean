import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34b:11–14. The first flag marks a recipient fit for some service, as an impure priest is for communal offerings; such a case would be returnable even unstated (second flag), which is why the mishna must list the other cases too. Ḥanan the Egyptian holds no rule of rejection (first flag false), so blood returned to a fit priest (second flag) stays valid. Ravina here is Ravina I, the colleague of Rav Ashi. -/
namespace Talmud.UnfitHandsAndNoRejection
open Catalog

def paragraph11 : List String := ["וצריכא", "דאי", "אשמעינן", "פסול", "הוה", "אמינא", "מאי", "פסול", "טמא", "דחזי", "לעבודת", "ציבור", "אבל", "שמאל", "לא"]
def paragraph12 : List String := ["ואי", "אשמעינן", "שמאל", "דאית", "ליה", "הכשירא", "ביום", "הכיפורים", "אבל", "כלי", "חול", "לא"]
def paragraph13 : List String := ["ואי", "אשמעינן", "כלי", "חול", "משום", "דחזו", "לקדושינהו", "אבל", "הנך", "אימא", "לא", "צריכא"]
def paragraph14 : List String := ["וליהוי", "ליה", "דחוי", "אמר", "ליה", "רבינא", "לרב", "אשי", "הכי", "אמר", "רב", "ירמיה", "מדיפתי", "משמיה", "דרבא", "הא", "מני", "חנן", "המצרי", "הוא", "דלית", "ליה", "דחויין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev returnable (fitForSomeService namedInMishna : Bool) := fitForSomeService || namedInMishna
abbrev bloodStillValid (rejectionApplies returnedToFit : Bool) := returnedToFit && !rejectionApplies

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 44).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 45).take 2 = ["לרב", "אשי"]) else
  if p = «rav-yirmeyah-of-difti» then decide ((words.drop 51).take 1 = ["מדיפתי"]) else
  if p = «rava» then decide ((words.drop 53).take 1 = ["דרבא"]) else
  if p = «chanan-the-egyptian» then decide ((words.drop 56).take 2 = ["חנן", "המצרי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     inPassage «rava» = true ∧
     inPassage «chanan-the-egyptian» = true ∧
     (words.drop 8).take 4 = ["טמא", "דחזי", "לעבודת", "ציבור"]) ∧
    (returnable true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     inPassage «rava» = true ∧
     inPassage «chanan-the-egyptian» = true ∧
     (words.drop 56).take 6 = ["חנן", "המצרי", "הוא", "דלית", "ליה", "דחויין"]) ∧
    (bloodStillValid false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.UnfitHandsAndNoRejection
