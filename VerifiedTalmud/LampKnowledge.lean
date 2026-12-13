import VerifiedTalmud.Catalog

namespace Talmud.LampKnowledge
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:6:1–2.
MODELING: Haggai asks about a lamp that went out before dark but was discovered afterward. Compare event time with knowledge, leaving permissibility open. Treat onset as the first nighttime unit. -/

def question (p : Person) (out : Nat) (onset : Nat) (known : Nat) := p=«rabbi-haggai» ∧ (out<onset ∧ onset≤known)

theorem criterion (out : Nat) (onset : Nat) (known : Nat) (h : question «rabbi-haggai» out onset known) : out<known := by
  unfold question at *
  grind

theorem consequence (out : Nat) (onset : Nat) (known : Nat) (h : known=out+1) : question «rabbi-haggai» out onset known ↔ known=onset := by
  unfold question at *
  grind

end Talmud.LampKnowledge
