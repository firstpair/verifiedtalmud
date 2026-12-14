import VerifiedTalmud.Catalog
/-! 98a:10–11. Times are counted from the first call; the verse “a second time” implies no third time. Jonah ben Amittai is the prophet named in II Kings 14:25. Ravina limits the rule to Nineveh: a third prophecy on another matter, the border of Israel, remains possible. Rav Naḥman bar Yitzḥak reads the verse differently, as a comparison of Nineveh’s reversal to Israel’s. -/
namespace Talmud.JonahAndTheThirdProphecy
open Catalog

def paragraph10 : List String := ["אמר", "מר", "ויהי", "דבר", "ה'", "אל", "יונה", "שנית", "לאמר", "שנית", "דברה", "עמו", "שכינה", "שלישית", "לא", "דברה", "עמו", "והא", "כתיב", "(מלכים", "ב", "יד,", "כה)", "הוא", "השיב", "[את]", "גבול", "ישראל", "מלבא", "חמת", "עד", "ים", "הערבה", "כדבר", "ה'", "אשר", "דבר", "ביד", "עבדו", "יונה", "בן", "אמתי", "הנביא"]
def paragraph11 : List String := ["אמר", "רבינא", "על", "עסקי", "נינוה", "קאמר", "רב", "נחמן", "בר", "יצחק", "אמר", "הכי", "קאמר", "כדבר", "ה'", "אשר", "דבר", "ביד", "עבדו", "הנביא", "כשם", "שנהפך", "לנינוה", "מרעה", "לטובה", "כך", "בימי", "ירבעם", "בן", "יואש", "נהפך", "להם", "לישראל", "מרעה", "לטובה"]

def words : List String := paragraph10 ++ paragraph11
abbrev spokeAbout (time : Nat) (nineveh : Bool) : Bool := decide (time ≤ 2) || !nineveh

def inPassage (p : Person) : Bool :=
  if p = «jonah» then decide ((words.drop 39).take 3 = ["יונה", "בן", "אמתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 43).take 2 = ["אמר", "רבינא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 49).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «yerovam-(son-of-jehoash)» then decide ((words.drop 70).take 3 = ["ירבעם", "בן", "יואש"]) else
  false

theorem textualCase  :
    (inPassage «jonah» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «yerovam-(son-of-jehoash)» = true ∧
     (words.drop 9).take 8 = ["שנית", "דברה", "עמו", "שכינה", "שלישית", "לא", "דברה", "עמו"]) ∧
    (spokeAbout 2 true = true ∧ spokeAbout 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jonah» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «yerovam-(son-of-jehoash)» = true ∧
     (words.drop 45).take 4 = ["על", "עסקי", "נינוה", "קאמר"]) ∧
    (spokeAbout 3 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JonahAndTheThirdProphecy
