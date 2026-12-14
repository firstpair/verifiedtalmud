import VerifiedTalmud.Catalog
/-! 94a:1. Encode Rav Ashi’s proposed case, with inadvertence about food and vessel and distinct discoveries. Compare the earlier deliberate treatment of the vessel. Model the conditions for invoking the disagreement, without deciding the underlying dispute. -/
namespace Talmud.AshiSeparateDiscoveries
open Catalog

def words : List String := ["ששגג", "על", "האוכלין", "והזיד", "על", "הכלי", "מתקיף", "לה", "רב", "אשי", "והא", "אף", "על", "הכלי", "קתני", "אלא", "א\"ר", "אשי", "כגון", "ששגג", "בזה", "ובזה", "ונודע", "לו", "וחזר", "ונודע", "לו", "ובפלוגתא", "דרבי", "יוחנן", "ור\"ש", "בן", "לקיש:"]

abbrev fits (food vessel separate : Bool) := food && vessel && separate

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 9).take 1 = ["אשי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 32).take 1 = ["לקיש:"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 6 = ["ששגג", "על", "האוכלין", "והזיד", "על", "הכלי"] ∧
     (words.drop 18).take 9 = ["כגון", "ששגג", "בזה", "ובזה", "ונודע", "לו", "וחזר", "ונודע", "לו"]) ∧
    (fits f false s ≠ fits f true s ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (f v x y : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 27).take 6 = ["ובפלוגתא", "דרבי", "יוחנן", "ור\"ש", "בן", "לקיש:"]) ∧
    (fits f v x ≠ fits f v y ↔ f = true ∧ v = true ∧ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases v <;> cases x <;> cases y <;> decide

end Talmud.AshiSeparateDiscoveries
