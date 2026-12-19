import VerifiedTalmud.Catalog
/-! 44a:14. For Rabbi Abbahu’s report from Rabbi Yoḥanan compare reaching the required quantity by combination with a rule treating perceptible flavor as substance. Hold the remaining conditions of each argument fixed. The example on the next page is water in which grapes were soaked. In the abstraction, a taste test can be met even when the proposed quantity test is not. The objection concerns which rule this word teaches. -/
namespace Talmud.SoakedGrapesAndCompetingRules
open Catalog

def words : List String := ["והאי", "משרת", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדתניא", "משרת"]

def context43bp12 : List String := ["א\"ר", "אבהו", "אמר", "רבי", "יוחנן", "כל", "איסורין", "שבתורה", "אין", "היתר", "מצטרף", "לאיסור", "חוץ", "מאיסורי", "נזיר", "שהרי", "אמרה", "תורה", "(במדבר", "ו,", "ג)", "משרת"]
def context44bp1 : List String := ["ליתן", "טעם", "כעיקר", "שאם", "שרה", "ענבים", "במים", "ויש", "בהן", "טעם", "יין", "חייב"]
def byTaste (taste _reaches : Bool) := taste
def byTotal (_taste reaches : Bool) := reaches
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context43bp12.drop 0).take 2 = ["א\"ר", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context43bp12.drop 2).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (t q : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["והאי", "משרת", "להכי", "הוא", "דאתא"]) ∧
    (((context44bp1.drop 0).take 3 = ["ליתן", "טעם", "כעיקר"]) ∧ (byTaste t q = byTotal t q ↔ t = q)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases q <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["האי", "מיבעי", "ליה", "לכדתניא", "משרת"]) ∧
    (((context44bp1.drop 0).take 3 = ["ליתן", "טעם", "כעיקר"]) ∧ (byTaste true false = true ∧ byTotal true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoakedGrapesAndCompetingRules
