import VerifiedTalmud.Catalog
import VerifiedTalmud.RuthLine
/-! Nazir 23b:10 compared with Horayot 10b:18. SOURCE: both report descent
from Balak and name Ruth as Eglon's granddaughter. Only the longer genealogy
goes on to name Balak as Eglon's grandfather. MODEL: generation offsets. -/
namespace Talmud.RuthWitness
open Catalog

def shorter (g : Person → Nat) := g «balaq» < g «ruth» ∧ g «ruth» = g «eglon» + 2

theorem carry (g : Person → Nat) (h : RuthLine.reported g) : shorter g := by
  exact ⟨by have t := (RuthLine.distance _ h).1; omega,h.2⟩

theorem missing (g : Person → Nat) (h : shorter g) :
    RuthLine.reported g ↔ g «eglon» = g «balaq» + 2 :=
  ⟨fun a => a.1, fun a => ⟨a,h.2⟩⟩

theorem gap (g : Person → Nat) (h : shorter g) :
    RuthLine.reported g ↔ g «ruth» = g «balaq» + 4 := by
  rw [missing _ h]
  have a := h.2
  omega

theorem variation (n : Nat) :
    ∃ g, shorter g ∧ g «balaq» = n ∧ g «ruth» = n + 3 ∧ ¬RuthLine.reported g := by
  refine ⟨fun p => if p = «balaq» then n else if p = «eglon» then n+1 else n+3, ?_⟩
  simp [shorter,RuthLine.reported,show «ruth» ≠ «balaq» by decide,show «ruth» ≠ «eglon» by decide,
    show «eglon» ≠ «balaq» by decide] <;> omega

end Talmud.RuthWitness
