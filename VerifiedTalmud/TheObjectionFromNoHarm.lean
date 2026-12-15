import VerifiedTalmud.Catalog
/-! 34b:10. Read the abbreviation as Reish Lakish and preserve the directional preposition on Rabbi Yoḥanan. Hold the miscarriage case fixed. The cited clause leaves the other branch unspecified. -/
namespace Talmud.TheObjectionFromNoHarm
open Catalog

def words : List String := ["איתיביה", "ר\"ל", "לרבי", "יוחנן", "(שמות", "כא,", "כב)", "ולא", "יהיה", "אסון", "ענוש", "יענש"]

abbrev objection := words.take 4
abbrev fineRequired (harm : Bool) : Option Bool := if harm then none else some true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["איתיביה", "ר\"ל", "לרבי", "יוחנן"]) ∧
    (objection.drop 1 = ["ר\"ל","לרבי","יוחנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (harm : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["ולא", "יהיה", "אסון", "ענוש", "יענש"]) ∧
    (fineRequired harm = some true ↔ harm = false) := by
  refine ⟨by decide, ?_⟩
  cases harm <;> decide

end Talmud.TheObjectionFromNoHarm
