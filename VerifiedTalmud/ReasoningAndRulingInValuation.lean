import VerifiedTalmud.Catalog
/-! 5b:16. The proposed analogy requires competence alongside exclusion from the class of persons valued. Separate being valued from undertaking a valuation. Assume the cited exclusion from Temple contributions bars the latter. -/
namespace Talmud.ReasoningAndRulingInValuation
open Catalog

def words : List String := ["טעמא", "דרבי", "יהודה", "מסתברא", "דקא", "מייתי", "ליה", "מטומטום", "ואנדרוגינוס", "דאף", "על", "גב", "דבני", "דעה", "נינהו", "מעטינהו", "רחמנא", "הלכתיה", "לא", "מסתברא", "דכתיב", "לא", "לכם", "ולנו", "לבנות", "(את)", "בית", "אלהינו"]

abbrev precedent (competent valued : Bool) := competent = true ∧ valued = false
abbrev mayVow (mayContribute : Bool) := mayContribute

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (c v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 8 = ["דאף", "על", "גב", "דבני", "דעה", "נינהו", "מעטינהו", "רחמנא"]) ∧
    (precedent c v ↔ ¬ (c = true → v = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["טעמא", "דרבי", "יהודה", "מסתברא"] ∧
     (words.drop 17).take 3 = ["הלכתיה", "לא", "מסתברא"] ∧
     (words.drop 21).take 4 = ["לא", "לכם", "ולנו", "לבנות"]) ∧
    (precedent true false ∧ mayVow false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReasoningAndRulingInValuation
