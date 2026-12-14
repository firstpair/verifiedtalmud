import VerifiedTalmud.Catalog
/-! 26a:2–3. The first flag marks later fermentation, which reveals it was produce from the start. Some was left in a cup to watch it; the first flag marks that test. -/
namespace Talmud.TemedThatFermentedLater
open Catalog

def paragraph2 : List String := ["וא\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "תמד", "שלקחו", "בכסף", "מעשר", "ולבסוף", "החמיץ", "קנה", "מעשר", "מ\"ט", "איגלאי", "מילתא", "למפרע", "דפירא", "הוא"]
def paragraph3 : List String := ["אלא", "מתניתין", "דקתני", "החמיץ", "אין", "לא", "החמיץ", "לא", "דלמא", "אי", "שבקיה", "הוה", "מחמיץ", "אמר", "רבה", "כששייר", "ממנו", "בכוס", "ולא", "החמיץ"]

def words : List String := paragraph2 ++ paragraph3
abbrev acquiresTithe (fermentedLater bought : Bool) := fermentedLater && bought
abbrev knownNotProduce (leftInCup fermented : Bool) := leftInCup && !fermented

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 5 = ["נחמן", "אמר", "רבה", "בר", "אבוה"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 1).take 5 = ["נחמן", "אמר", "רבה", "בר", "אבוה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 33).take 3 = ["אמר", "רבה", "כששייר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 4 = ["ולבסוף", "החמיץ", "קנה", "מעשר"]) ∧
    (acquiresTithe true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 35).take 5 = ["כששייר", "ממנו", "בכוס", "ולא", "החמיץ"]) ∧
    (knownNotProduce true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TemedThatFermentedLater
