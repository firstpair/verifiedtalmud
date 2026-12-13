import VerifiedTalmud.Catalog

namespace Talmud.SeedSpelling
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 9:2:3.
MODELING: Compare Haggai’s count of five and the cited Judah count of six. Treat them as candidate totals only. Require a single central planting, holding the perimeter count open. -/

def fits (p : Person) (edge : Nat) :=
 (p=«rabbi-haggai» ∧ (edge+1=5)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (edge+1=6))

theorem contrast (edge : Nat) : fits «rabbi-haggai» edge ↔ fits «rabbi-yehudah-b-ilai» (edge+1) := by
  have ne : «rabbi-haggai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold fits; grind

theorem intersection (edge : Nat) : fits «rabbi-haggai» edge ∨ fits «rabbi-yehudah-b-ilai» edge ↔ edge=4 ∨ edge=5 := by
  have ne : «rabbi-haggai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold fits; grind

end Talmud.SeedSpelling
