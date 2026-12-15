import VerifiedTalmud.Catalog
/-! 38a:1–2. Model a later choice between two teachers separately from discovering where one has arrived. In Yohanan’s explanation the traveler may still be ignorant of the established direction. -/
namespace Talmud.ArrivalBeforeTheEruvFixesDirection
open Catalog

def paragraph1 : List String := ["והוינן", "בה", "מ\"ש", "לכאן", "ולכאן", "דלא", "דאין", "ברירה", "מזרח", "ומערב", "נמי", "אין", "ברירה"]
def paragraph2 : List String := ["וא\"ר", "יוחנן", "וכבר", "בא", "חכם", "אלמא", "לית", "ליה", "לר'", "יוחנן", "ברירה"]

def words : List String := paragraph1 ++ paragraph2
abbrev interpreter := «rabbi-yochanan-b-napacha»
abbrev fixedBefore (arrived laterChoice : Bool) := arrived && !laterChoice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["וא\"ר", "יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 5 = ["לכאן", "ולכאן", "דלא", "דאין", "ברירה"] ∧
     (words.drop 15).take 3 = ["וכבר", "בא", "חכם"]) ∧
    (fixedBefore a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 5 = ["וא\"ר", "יוחנן", "וכבר", "בא", "חכם"] ∧
     (words.drop 18).take 6 = ["אלמא", "לית", "ליה", "לר'", "יוחנן", "ברירה"]) ∧
    (interpreter = «rabbi-yochanan-b-napacha» ∧ fixedBefore a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ArrivalBeforeTheEruvFixesDirection
