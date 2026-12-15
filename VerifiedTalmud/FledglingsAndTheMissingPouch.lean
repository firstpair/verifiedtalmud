import VerifiedTalmud.Catalog
/-! 10b:11. In the joint explanation, allow independent movement as one possible cause of disappearance. Restrict explanations to hopping away or outside removal. The aligned comparison gives the pouch no independent motion. -/
namespace Talmud.FledglingsAndTheMissingPouch
open Catalog

def words : List String := ["אפילו", "תימא", "רבנן", "הא", "אתמר", "עלה", "רבי", "יוחנן", "ור\"א", "דאמרי", "תרוייהו", "שאני", "גוזלות", "הואיל", "ועשויין", "לדדות"]

abbrev possible (hops taken : Bool) := hops || taken

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 1 = ["ור\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 7 = ["רבי", "יוחנן", "ור\"א", "דאמרי", "תרוייהו", "שאני", "גוזלות"]) ∧
    (possible true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 3 = ["הואיל", "ועשויין", "לדדות"]) ∧
    (possible false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FledglingsAndTheMissingPouch
