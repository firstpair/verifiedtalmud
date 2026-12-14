import VerifiedTalmud.Catalog
/-! 116b:10–12. Whatever the Sages enacted they modelled on Torah law, so a rabbinic matza obligation follows the Torah pattern. The flags mark a Torah-level obligation and an enactment modelled on Torah law. “This son of ours” has an extra word and excludes the blind; “because of this” is needed for matza and bitter herbs and excludes nobody. -/
namespace Talmud.BlindSagesAndTheHaggadah
open Catalog

def paragraph10 : List String := ["מכלל", "דרב", "אחא", "בר", "יעקב", "סבר", "מצה", "בזמן", "הזה", "דאורייתא", "והא", "רב", "אחא", "בר", "יעקב", "הוא", "דאמר", "מצה", "בזמן", "הזה", "דרבנן", "קסבר", "כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תיקון"]
def paragraph11 : List String := ["לרב", "ששת", "ולרב", "יוסף", "נמי", "הא", "ודאי", "כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תיקון"]
def paragraph12 : List String := ["הכי", "השתא", "בשלמא", "התם", "מדהוה", "ליה", "למיכתב", "בננו", "הוא", "וכתיב", "בננו", "זה", "ש\"מ", "פרט", "לסומין", "הוא", "דאתא", "אבל", "הכא", "אי", "לאו", "בעבור", "זה", "מאי", "לכתוב", "אלא", "בעבור", "מצה", "ומרור", "הוא", "דאתא:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev followsTorahPattern (torahLevel enactedLikeTorah : Bool) : Bool := torahLevel || enactedLikeTorah
abbrev blindExcluded (verseHasExtraWord likeTorah : Bool) : Bool := verseHasExtraWord && likeTorah

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 11).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  if p = «rav-sheshet» then decide ((words.drop 28).take 2 = ["לרב", "ששת"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 2 = ["ולרב", "יוסף"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 22).take 6 = ["כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תיקון"]) ∧
    (followsTorahPattern false true = true ∧ followsTorahPattern false false = false ∧ followsTorahPattern true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 54).take 4 = ["פרט", "לסומין", "הוא", "דאתא"]) ∧
    (blindExcluded true true = true ∧ blindExcluded false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BlindSagesAndTheHaggadah
