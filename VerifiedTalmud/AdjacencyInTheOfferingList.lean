import VerifiedTalmud.Catalog
/-! 44b:7. Use successive integer positions for the order of offerings. The Rabbis read the adjacent terms as requiring immediate succession. Model the question only. If the meal offering follows but fails the immediate succession test, the next position is strictly between them. -/
namespace Talmud.AdjacencyInTheOfferingList
open Catalog

def words : List String := ["אלא", "היינו", "טעמייהו", "דרבנן", "דכתיב", "(ויקרא", "כג,", "לז)", "עולה", "ומנחה", "ורבי", "נמי", "הכתיב", "עולה", "ומנחה"]

abbrev immediate1300 (burnt meal : Nat) := meal = burnt + 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 1 = ["ורבי"]) else
  false

theorem textualCase (b m x : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 2 = ["עולה", "ומנחה"]) ∧
    (immediate1300 b m → ¬ (b < x ∧ x < m)) := by
  refine ⟨by decide, ?_⟩
  unfold immediate1300
  omega

theorem consequence (b m : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 5 = ["ורבי", "נמי", "הכתיב", "עולה", "ומנחה"]) ∧
    (b < m → ¬ immediate1300 b m → b < b + 1 ∧ b + 1 < m) := by
  refine ⟨by decide, ?_⟩
  unfold immediate1300
  omega

end Talmud.AdjacencyInTheOfferingList
