import VerifiedTalmud.Catalog
/-! 91b:19. The flag says whether one follows bar Padda. It remains difficult. -/
namespace Talmud.DifficultForBarPadda
open Catalog

def words : List String := ["[ודאי]", "לבר", "פדא", "קשיא"]

abbrev difficult2840 (barPadda : Bool) : Bool := barPadda

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((words.drop 1).take 2 = ["לבר", "פדא"]) else
  false

theorem textualCase  :
    (inPassage «bar-padda» = true ∧
     (words.drop 0).take 4 = ["[ודאי]", "לבר", "פדא", "קשיא"]) ∧
    (difficult2840 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «bar-padda» = true ∧
     (words.drop 1).take 3 = ["לבר", "פדא", "קשיא"]) ∧
    (difficult2840 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DifficultForBarPadda
