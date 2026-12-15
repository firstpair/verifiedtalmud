import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 54b:24–25. The flags mark that Rav Taḥalifa of the West heard it and that he went and said it before Rabbi Abbahu. The flag marks the reading of set times. Rabbi Abbahu derives signposts from “set up signposts”, Rava reads “make set times for the Torah”. -/
namespace Talmud.SignpostsAndSetTimesForTorah
open Catalog

def paragraph24 : List String := ["שמעה", "רב", "תחליפא", "ממערבא", "אזל", "אמרה", "קמיה", "דר'", "אבהו", "אמר", "אתון", "מהתם", "מתניתו", "לה", "אנן", "מהכא", "מתנינן", "לה", "(ירמיהו", "לא,", "כא)", "הציבי", "לך", "ציונים", "שימי", "לך", "וגו'", "עשו", "ציונים", "לתורה", "ומאי", "משמע", "דהאי", "ציון", "לישנא", "דסימנא", "הוא", "דכתיב", "(יחזקאל", "לט,", "טו)", "וראה", "עצם", "אדם", "ובנה", "אצלו", "ציון"]
def paragraph25 : List String := ["ר'", "אליעזר", "אמר", "מהכא", "(משלי", "ז,", "ד)", "אמור", "לחכמה", "אחותי", "את", "ומודע", "לבינה", "תקרא", "עשה", "מודעים", "לתורה", "רבא", "אמר", "עשה", "מועדים", "לתורה"]

def words : List String := paragraph24 ++ paragraph25
abbrev reported (p : Person) (heard went : Bool) : Bool := decide (p = «rav-tahlifa-b-maarava») && heard && went
abbrev derivedBy (setTimes : Bool) : Person := if setTimes then «rava» else «rabbi-abahu»

def inPassage (p : Person) : Bool :=
  if p = «rav-tahlifa-b-maarava» then decide ((words.drop 1).take 3 = ["רב", "תחליפא", "ממערבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 8).take 1 = ["אבהו"]) else
  if p = «rava» then decide ((words.drop 64).take 1 = ["רבא"]) else
  false

theorem textualCase (h w : Bool) :
    (inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["שמעה", "רב", "תחליפא", "ממערבא", "אזל", "אמרה"]) ∧
    (reported «rav-tahlifa-b-maarava» h w = true ↔ h = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence  :
    (inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rava» = true ∧
     (words.drop 64).take 5 = ["רבא", "אמר", "עשה", "מועדים", "לתורה"]) ∧
    (derivedBy true = «rava» ∧ derivedBy false = «rabbi-abahu») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignpostsAndSetTimesForTorah
