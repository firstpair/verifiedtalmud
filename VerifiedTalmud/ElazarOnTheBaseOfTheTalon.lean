import VerifiedTalmud.Catalog
/-! 121a:13. The label embedded denotes the part at the base within the flesh. The two-part model selects only the embedded region. The exposed part lies outside this identification. -/
namespace Talmud.ElazarOnTheBaseOfTheTalon
open Catalog

def words : List String := ["צפרנים", "אמר", "רבי", "אלעזר", "מקום", "המובלעים", "בבשר"]

inductive Portion where | embedded | exposed deriving DecidableEq
abbrev included (p : Portion) := decide (p = .embedded)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 7 = ["צפרנים", "אמר", "רבי", "אלעזר", "מקום", "המובלעים", "בבשר"]) ∧
    (included .embedded = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 3 = ["מקום", "המובלעים", "בבשר"]) ∧
    ([Portion.embedded,.exposed].filter included = [.embedded] ∧ included .exposed = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarOnTheBaseOfTheTalon
