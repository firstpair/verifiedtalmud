import VerifiedTalmud.Catalog
/-! 46b:20–21. A true flag marks people emptied of commandments. Rabbi Elazar, who gives it, is unnamed because several sages bear the name. A true flag records that the verse already states where they came from, which closes that reading here. -/
namespace Talmud.LittleYouths
open Catalog

def paragraph20 : List String := ["אמרו", "לו", "עלה", "שהקרחת", "עלינו", "את", "המקום", "מאי", "ונערים", "קטנים", "אמר", "ר'", "אלעזר", "שמנוערים", "מן", "המצות", "קטנים", "שהיו", "מקטני", "אמנה", "תנא", "נערים", "היו", "ובזבזו", "עצמן", "כקטנים"]
def paragraph21 : List String := ["מתקיף", "לה", "רב", "יוסף", "ודלמא", "על", "שם", "מקומן", "מי", "לא", "כתיב", "(מלכים", "ב", "ה,", "ב)", "וארם", "יצאו", "גדודים", "וישבו", "מארץ", "ישראל", "נערה", "קטנה", "וקשיא", "לן", "נערה", "וקטנה", "ואמר", "ר'", "פדת", "קטנה", "דמן", "נעורן", "התם", "לא", "מפרש", "מקומה", "הכא", "מפורש", "מקומן"]

def words : List String := paragraph20 ++ paragraph21
abbrev calledYouths (emptyOfCommandments : Bool) := emptyOfCommandments
abbrev placeReadingOpen (placeStated : Bool) := !placeStated

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 28).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-pedat» then decide ((words.drop 55).take 1 = ["פדת"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 13).take 3 = ["שמנוערים", "מן", "המצות"]) ∧
    (calledYouths e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 59).take 7 = ["התם", "לא", "מפרש", "מקומה", "הכא", "מפורש", "מקומן"]) ∧
    (placeReadingOpen s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LittleYouths
