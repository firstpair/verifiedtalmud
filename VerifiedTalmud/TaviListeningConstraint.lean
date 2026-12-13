import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 2:1:3. The account of Tavi in Rabban Gamliel’s sukkah balances hearing the Sages with avoiding displacement.
MODEL: Model the under-bed alternative by remaining inside without occupying a regular place. As in the reply, assume the outside option does not supply the desired hearing and an ordinary place would crowd the Sages.
-/
namespace Talmud.TaviListeningConstraint
open Catalog

def test (v w : Person) (i h c p : Prop) := v=«tavi» ∧ w=«rabban-gamliel» ∧ ((h → i) ∧ (c → ¬p) ∧ (p → i))

theorem criterion (i h c p : Prop) (q : test «tavi» «rabban-gamliel» i h c p) (a : h) (b : c) :
    i ∧ ¬p := by
  simp [test,«tavi»,«rabban-gamliel»] at * <;> grind

theorem boundary (h c : Prop) :
    test «tavi» «rabban-gamliel» False h c False ∨ test «tavi» «rabban-gamliel» True h c True ↔ ¬h ∨ ¬c := by
  simp [test,«tavi»,«rabban-gamliel»] at * <;> grind

end Talmud.TaviListeningConstraint
