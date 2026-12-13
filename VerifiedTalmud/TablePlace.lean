import VerifiedTalmud.Catalog

namespace Talmud.TablePlace
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:8:1–2.
MODELING: Keep the elders’ observed arrangement separate from their reported response. The handbreadth is space for a table, without inferring other sukkah dimensions. -/

def visit (host : Person) (body table : Prop) :=
  host = «rabbi-yochanan-hachorani» ∧ body ∧ ¬ table
def adequate (body : Prop) (free unit : Nat) := body ∧ unit ≤ free

theorem test (b t : Prop) (h : visit «rabbi-yochanan-hachorani» b t) (f u : Nat) :
    (adequate b f u ↔ u ≤ f) ∧ ¬ (b ∧ t) := by
  exact ⟨and_iff_right h.2.1,fun e => h.2.2 e.2⟩

theorem notObserved (u : Nat) (pos : 0 < u) :
    ∃ b t, visit «rabbi-yochanan-hachorani» b t ∧
      adequate b u u ∧ ¬ adequate b (u-1) u := by
  exact ⟨True,False,⟨rfl,trivial,id⟩,⟨trivial,Nat.le_refl _⟩,fun h => by have := h.2; omega⟩

theorem noProof (b t : Prop) (h : visit «rabbi-yochanan-hachorani» b t) :
    ¬ (b → b ∧ t) := by
  exact fun e => h.2.2 (e h.2.1).2

end Talmud.TablePlace
