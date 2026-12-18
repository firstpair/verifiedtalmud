import VerifiedTalmud.Catalog
/-! 24b:4–6. Track the two proposed degrees separately. The sages answer Joshua by denying a second degree from a second degree. This clause alone is compatible with either answer about a third degree. The alternative reading denies both outcomes. The absence of both is the unique counterexample to inferring a third degree from the sages’ denial alone. -/
namespace Talmud.WhatTheDenialOfSecondDegreeLeavesOpen
open Catalog

def paragraph4 : List String := ["ולפסול", "אבל", "לא", "לטמא", "תנאי", "היא", "דתנן", "כל", "הפוסל", "בתרומה", "מטמא", "ידים", "להיות", "שניות", "ויד", "מטמא", "חבירתה", "דברי", "ר'", "יהושע", "וחכ\"א", "ידים", "שניות", "הן", "ואין", "שני", "עושה", "שני", "(בחולין)"]
def paragraph5 : List String := ["מאי", "לאו", "שני", "הוא", "דלא", "עביד", "הא", "שלישי", "עביד"]
def paragraph6 : List String := ["דלמא", "לא", "שני", "עביד", "ולא", "שלישי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev compatible1902 (second _third : Bool) := !second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 18).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 14).take 3 = ["ויד", "מטמא", "חבירתה"] ∧
     (words.drop 24).take 5 = ["ואין", "שני", "עושה", "שני", "(בחולין)"]) ∧
    (compatible1902 false t = true ∧ compatible1902 true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 29).take 9 = ["מאי", "לאו", "שני", "הוא", "דלא", "עביד", "הא", "שלישי", "עביד"] ∧
     (words.drop 38).take 6 = ["דלמא", "לא", "שני", "עביד", "ולא", "שלישי"]) ∧
    ((compatible1902 s t = true ∧ t = false) ↔ s = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.WhatTheDenialOfSecondDegreeLeavesOpen
