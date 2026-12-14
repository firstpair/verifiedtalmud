import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10a:9–11. A true flag means he handled them before the festival. The House of Hillel accept verbal designation. Rav Ḥanan bar Ami limits the dispute to the first brood. The model keeps the Mishnah’s two tests. -/
namespace Talmud.FirstPoolDispute
open Catalog

def paragraph9 : List String := ["אמר", "רבי", "יוחנן", "מוחלפת", "השיטה", "(אי", "נמי)", "עד", "כאן", "לא", "קאמרי", "בית", "הלל", "הכא", "אלא", "משום", "דאין", "בנין", "בכלים", "ואין", "סתירה", "בכלים", "אבל", "התם", "לא:"]
def paragraph10 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "לא", "יטול", "אלא", "אם", "כן", "נענע", "מבעוד", "יום", "ובית", "הלל", "אומרים", "עומד", "ואומר", "זה", "וזה", "אני", "נוטל:"]
def paragraph11 : List String := ["גמ׳", "אמר", "רב", "חנן", "בר", "אמי", "מחלוקת", "בבריכה", "ראשונה", "דבית", "שמאי", "סברי", "גזרינן", "דלמא", "אתי", "לאמלוכי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev shammaiAllows (shookBefore : Bool) := shookBefore
abbrev hillelAllows (_shookBefore : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rav-hanan-b-ami» then decide ((words.drop 49).take 3 = ["חנן", "בר", "אמי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hanan-b-ami» = true ∧
     (words.drop 29).take 8 = ["לא", "יטול", "אלא", "אם", "כן", "נענע", "מבעוד", "יום"] ∧
     (words.drop 40).take 6 = ["עומד", "ואומר", "זה", "וזה", "אני", "נוטל:"]) ∧
    (shammaiAllows s ≠ hillelAllows s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hanan-b-ami» = true ∧
     (words.drop 52).take 3 = ["מחלוקת", "בבריכה", "ראשונה"]) ∧
    (shammaiAllows true = true ∧ hillelAllows true = true ∧ (shammaiAllows s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FirstPoolDispute
