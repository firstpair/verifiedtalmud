import VerifiedTalmud.Catalog
/-! 39a:1–3. The first flag says the view is Rabbi Meir’s, the second that the one consecrated is a slave. A person does not speak in vain, so for Rabbi Meir the words consecrate his value, for slave and free man alike. For the Rabbis a slave stands for his value, but a free man does not, so they could not read his consecration as one of value. -/
namespace Talmud.ConsecratingOnlyHisValue
open Catalog

def paragraph1 : List String := ["הא", "מני", "ר\"מ", "היא", "דאמר", "אין", "אדם", "מוציא", "דבריו", "לבטלה"]
def paragraph2 : List String := ["ה\"נ", "מסתברא", "דקתני", "סיפא", "וכן", "הוא", "שהקדיש", "עצמו", "עושה", "ואוכל", "שלא", "הקדיש", "אלא", "דמיו", "אי", "אמרת", "בשלמא", "ר\"מ", "היא", "שפיר"]
def paragraph3 : List String := ["אלא", "אי", "אמרת", "רבנן", "היא", "בשלמא", "עבדו", "לדמי", "קאי", "אלא", "איהו", "לדמי", "קאי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev meansValue (meir isSlave : Bool) : Bool := meir || isSlave

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["ר\"מ", "היא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 4 = ["שלא", "הקדיש", "אלא", "דמיו"]) ∧
    (meansValue true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 39).take 4 = ["אלא", "איהו", "לדמי", "קאי"]) ∧
    (meansValue false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConsecratingOnlyHisValue
