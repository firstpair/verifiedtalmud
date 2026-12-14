import VerifiedTalmud.Catalog
/-! 10a:14–15. The first flag says the item lies within his four cubits. The second says the ordinance of the Sages applies in that place. A poor person who fell on the pe’a is removed from it although it lies within his four cubits. The objection is that the ordinance did not operate. -/
namespace Talmud.FourCubitsAndPeah
open Catalog

def paragraph14 : List String := ["גמ׳", "אמר", "ריש", "לקיש", "משום", "אבא", "כהן", "ברדלא", "ארבע", "אמות", "של", "אדם", "קונות", "לו", "בכל", "מקום", "[מאי", "טעמא]", "תקינו", "רבנן", "דלא", "אתי", "לאנצויי", "אמר", "אביי", "מותיב", "ר'", "חייא", "בר", "יוסף", "פיאה", "אמר", "רבא", "מותיב", "ר'", "יעקב", "בר", "אידי", "נזיקין"]
def paragraph15 : List String := ["אמר", "אביי", "מותיב", "ר'", "חייא", "בר", "יוסף", "פיאה", "נטל", "מקצת", "פיאה", "וזרק", "על", "השאר", "אין", "לו", "בה", "כלום", "נפל", "לו", "עליה", "פרס", "טליתו", "עליה", "מעבירין", "אותו", "הימנה", "וכן", "בעומר", "שכחה"]

def words : List String := paragraph14 ++ paragraph15
abbrev acquiresForHim (withinFourCubits ordinanceApplies : Bool) := withinFourCubits && ordinanceApplies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «abba-cohen-b-delaiah» then decide ((words.drop 5).take 3 = ["אבא", "כהן", "ברדלא"]) else
  if p = «abaye» then decide ((words.drop 23).take 3 = ["אמר", "אביי", "מותיב"]) else
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 27).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «rava» then decide ((words.drop 31).take 3 = ["אמר", "רבא", "מותיב"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 35).take 3 = ["יעקב", "בר", "אידי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abba-cohen-b-delaiah» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     (words.drop 8).take 8 = ["ארבע", "אמות", "של", "אדם", "קונות", "לו", "בכל", "מקום"]) ∧
    (acquiresForHim true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abba-cohen-b-delaiah» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     (words.drop 57).take 9 = ["נפל", "לו", "עליה", "פרס", "טליתו", "עליה", "מעבירין", "אותו", "הימנה"]) ∧
    (acquiresForHim true o = false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FourCubitsAndPeah
