import VerifiedTalmud.Catalog

namespace Talmud.SpeechNovelty
open Catalog
set_option autoImplicit false

def novel (p : Person) (d c a : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (d → c ∨ a)

theorem resolution (c a : Prop) (x : novel «rabbi-shmuel-b-nahmani» True c a) (h : ¬c) : a ∧ ¬ novel «rabbi-shmuel-b-nahmani» True c (¬a) := by
  unfold novel at *
  grind

theorem difference (d a : Prop) : (novel «rabbi-shmuel-b-nahmani» d False a ∧ ¬ novel «rabbi-shmuel-b-nahmani» d False False) ↔ d ∧ a := by
  unfold novel at *
  grind

end Talmud.SpeechNovelty
