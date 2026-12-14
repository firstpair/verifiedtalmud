import VerifiedTalmud.Catalog
/-! 91b:1–4. Rabbi Abbahu derives it from Abraham, who rose early in the morning to set out. Rav derives it from “and the sun rose for him”: Jacob stayed the night and left in the morning. The first flag marks night, the second a Torah scholar. -/
namespace Talmud.ScholarDepartsWithTheSun
open Catalog

def paragraph1 : List String := ["הנה", "הוא", "זורה", "את", "גורן", "השעורים"]
def paragraph2 : List String := ["רבי", "אבהו", "אמר", "מהכא", "(בראשית", "כב,", "ג)", "וישכם", "אברהם", "בבקר", "ויחבוש", "את", "וגו'"]
def paragraph3 : List String := ["ורבנן", "אמרי", "מהכא", "(בראשית", "לז,", "יד)", "לך", "נא", "ראה", "את", "שלום", "אחיך", "ואת", "שלום", "וגו'"]
def paragraph4 : List String := ["רב", "אמר", "מהכא", "(בראשית", "לב,", "לב)", "ויזרח", "לו", "השמש"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev proofFrom (p : Person) : Option Person := if p = «rabbi-abahu» then some «abraham» else none
abbrev mayLeave (night scholar : Bool) : Bool := !(night && scholar)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 6).take 4 = ["רבי", "אבהו", "אמר", "מהכא"]) else
  if p = «abraham» then decide ((words.drop 13).take 3 = ["וישכם", "אברהם", "בבקר"]) else
  if p = «rav» then decide ((words.drop 34).take 3 = ["רב", "אמר", "מהכא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 3 = ["וישכם", "אברהם", "בבקר"]) ∧
    (proofFrom «rabbi-abahu» = some «abraham» ∧ proofFrom «rav» = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rav» = true ∧
     (words.drop 40).take 3 = ["ויזרח", "לו", "השמש"]) ∧
    (mayLeave true true = false ∧ mayLeave false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ScholarDepartsWithTheSun
