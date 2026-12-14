import VerifiedTalmud.Catalog
/-! 45b:1–2. Positions: 0 inward of the beans, 1 the beans themselves, 2 outward. The beans are uncertain, but it is reasonable to treat them as inside. He found two bean-like protrusions at the opening of the skull, one on each side. -/
namespace Talmud.BeansAtTheOpeningOfTheSkull
open Catalog

def paragraph1 : List String := ["פולין", "יש", "מונחין", "על", "פי", "הקדרה", "מן", "הפולין", "ולפנים", "כלפנים", "מן", "הפולין", "ולחוץ", "כלחוץ", "ופולין", "עצמן", "איני", "יודע", "ומסתברא", "כלפנים"]
def paragraph2 : List String := ["רבי", "ירמיה", "בדק", "בעופא", "ואשכח", "כמין", "שני", "פולין", "מונחין", "על", "פי", "הקדרה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev likeInside (position : Nat) (reasoned : Bool) : Bool := position == 0 || (reasoned && position == 1)
abbrev beans (left right : Nat) : Nat := left + right

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 20).take 3 = ["רבי", "ירמיה", "בדק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 6).take 8 = ["מן", "הפולין", "ולפנים", "כלפנים", "מן", "הפולין", "ולחוץ", "כלחוץ"]) ∧
    (likeInside 0 false = true ∧ likeInside 2 true = false ∧ likeInside 1 false = false ∧ likeInside 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 25).take 6 = ["כמין", "שני", "פולין", "מונחין", "על", "פי"]) ∧
    (beans 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeansAtTheOpeningOfTheSkull
