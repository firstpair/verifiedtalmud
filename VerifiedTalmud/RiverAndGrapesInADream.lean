import VerifiedTalmud.Catalog
/-! 56b:9–10. The first flag marks rising early to say the favourable verse, the second another verse coming to mind first. If the ominous verse comes first, the omen is lost. He says “like grapes in the wilderness” before “their grapes are grapes of gall” comes to him; saying nothing gains nothing. -/
namespace Talmud.RiverAndGrapesInADream
open Catalog

def paragraph9 : List String := ["אמר", "ר'", "יהושע", "בן", "לוי", "הרואה", "נהר", "בחלום", "ישכים", "ויאמר", "הנני", "נוטה", "אליה", "כנהר", "שלום", "קודם", "שיקדמנו", "פסוק", "אחר", "(ישעיהו", "נט,", "יט)", "כי", "יבא", "כנהר", "צר", "הרואה", "צפור", "בחלום", "ישכים", "ויאמר", "כצפרים", "עפות", "כן", "יגן", "וגו'", "קודם", "שיקדמנו", "פסוק", "אחר", "(משלי", "כז,", "ח)", "כצפור", "נודדת", "מן", "קנה", "וגו'", "הרואה", "קדרה", "בחלום", "ישכים", "ויאמר", "ה'", "תשפות", "שלום", "לנו", "קודם", "שיקדמנו", "פסוק", "אחר", "(יחזקאל", "כד,", "ג)", "שפות", "הסיר", "שפות"]
def paragraph10 : List String := ["הרואה", "ענבים", "בחלום", "ישכים", "ויאמר", "(הושע", "ט,", "י)", "כענבים", "במדבר", "קודם", "שיקדמנו", "פסוק", "אחר", "(דברים", "לב,", "לב)", "ענבימו", "ענבי", "רוש", "הרואה", "הר", "בחלום", "ישכים", "ויאמר", "(ישעיהו", "נב,", "ז)", "מה", "נאוו", "על", "ההרים", "רגלי", "מבשר", "קודם", "שיקדמנו", "פסוק", "אחר", "(ירמיהו", "ט,", "ט)", "על", "ההרים", "אשא", "בכי", "ונהי"]

def words : List String := paragraph9 ++ paragraph10
abbrev goodOmen (saysGoodVerse otherVerseFirst : Bool) := saysGoodVerse && !otherVerseFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 8).take 7 = ["ישכים", "ויאמר", "הנני", "נוטה", "אליה", "כנהר", "שלום"]) ∧
    (goodOmen s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 75).take 6 = ["כענבים", "במדבר", "קודם", "שיקדמנו", "פסוק", "אחר"]) ∧
    (goodOmen true false = true ∧ goodOmen false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RiverAndGrapesInADream
