import VerifiedTalmud.Catalog
/-! 51b:2. Restrict the comparison to the heat classification used for insulation. Its value for manure determines the value for fine flax chaff. Apply the stated heat-adding classification in the eve-of-Shabbat case described by the aligned explanation. -/
namespace Talmud.FineFlaxInYehudasClassification
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "נעורת", "של", "פשתן", "דקה", "הרי", "היא", "כזבל"]

inductive Fill1318 where
  | flax | manure
  deriving DecidableEq
open Fill1318
abbrev heat1318 (m : Fill1318) (manureHeats : Bool) := match m with
  | flax | manure => manureHeats
abbrev permitted1318 (m : Fill1318) (h : Bool) := heat1318 m h = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 7 = ["נעורת", "של", "פשתן", "דקה", "הרי", "היא", "כזבל"]) ∧
    (permitted1318 flax h ↔ permitted1318 manure h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 3 = ["הרי", "היא", "כזבל"]) ∧
    (¬ permitted1318 flax true ∧ ¬ permitted1318 manure true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FineFlaxInYehudasClassification
