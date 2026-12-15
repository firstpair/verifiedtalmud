import VerifiedTalmud.Catalog
/-! 27b:12–14. The flags mark entering from the front (the east), entering right up to the Ark Cover, and reading “el” strictly. For the Rabbis the words exclude a roundabout path: such an entry incurs no death at the hand of Heaven. The baraita of the school of Rabbi Eliezer ben Ya’akov, cited here, is left unnamed because the catalog cannot yet tell the two Tannaim of that name apart. He reads “el” strictly: one is liable only on entering right before the Ark Cover. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Il’ai. -/
namespace Talmud.BeforeTheArkCoverFromTheEast
open Catalog

def paragraph12 : List String := ["ורבנן", "ה\"נ", "דלא", "צריך", "והאי", "דכתב", "רחמנא", "אל", "פני", "הכפרת", "למעוטי", "דרך", "משופש"]
def paragraph13 : List String := ["כדתנא", "דבי", "ר\"א", "בן", "יעקב", "אל", "פני", "הכפרת", "קדמה", "זה", "בנה", "אב", "כל", "מקום", "שנאמר", "פני", "אינו", "אלא", "פני", "קדים"]
def paragraph14 : List String := ["ורבי", "יהודה", "לימא", "קרא", "פני", "מאי", "אל", "ש\"מ", "אל", "דוקא", "ורבנן", "אל", "לאו", "דוקא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev liable (fromFront atCover elStrict : Bool) : Bool := fromFront && (!elStrict || atCover)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (c e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 9 = ["והאי", "דכתב", "רחמנא", "אל", "פני", "הכפרת", "למעוטי", "דרך", "משופש"]) ∧
    (liable false c e = false ∧ liable true c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 7 = ["ש\"מ", "אל", "דוקא", "ורבנן", "אל", "לאו", "דוקא"]) ∧
    (liable true c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BeforeTheArkCoverFromTheEast
