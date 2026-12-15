import VerifiedTalmud.Catalog
/-! 19b:1. The proposed reading of Yoḥanan’s half-damages statement puts both propulsion and damage in public space. The origin is retained while the place of damage changes. The later discussion revisits this answer. -/
namespace Talmud.TwoLocationsInThePebbleQuestion
open Catalog

def words : List String := ["והאמר", "ר'", "יוחנן", "אין", "חצי", "נזק", "חלוק", "לא", "לרשות", "היחיד", "ולא", "לרשות", "הרבים", "מאי", "לאו", "התיזה", "ברשות", "הרבים", "והזיקה", "ברשות", "הרבים", "לא", "התיזה", "ברה\"ר", "והזיקה", "ברשות", "היחיד"]

inductive Domain where | common | privateLand deriving DecidableEq
abbrev proposed := (Domain.common,Domain.common)
abbrev reply := (Domain.common,Domain.privateLand)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 8 = ["מאי", "לאו", "התיזה", "ברשות", "הרבים", "והזיקה", "ברשות", "הרבים"]) ∧
    (proposed.1 = proposed.2 ∧ proposed.1 = .common) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 6 = ["לא", "התיזה", "ברה\"ר", "והזיקה", "ברשות", "היחיד"]) ∧
    (reply.1 = proposed.1 ∧ reply.2 ≠ proposed.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoLocationsInThePebbleQuestion
