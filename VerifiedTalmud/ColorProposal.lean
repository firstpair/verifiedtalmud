import VerifiedTalmud.Catalog

namespace Talmud.ColorProposal
open Catalog
set_option autoImplicit false

inductive Object | crowns | instrument | garments
  deriving DecidableEq

def prohibited (period : Person) (o : Object) :=
  period = «aspasyanos» ∧ (o = .crowns ∨ o = .instrument)

def contemplated (_o : Object) := True

theorem difference (o : Object) :
    contemplated o ∧ ¬prohibited «aspasyanos» o ↔ o = .garments := by
  cases o <;> simp [contemplated,prohibited]

theorem no_blanket (f : Prop → Prop) :
    ¬∀ o, prohibited «aspasyanos» o ↔ f (contemplated o) := by
  intro h
  have a := h .crowns
  have b := h .garments
  simp [prohibited,contemplated] at a b
  exact b a

end Talmud.ColorProposal
