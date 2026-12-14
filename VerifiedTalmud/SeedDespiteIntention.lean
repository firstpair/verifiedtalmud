import VerifiedTalmud.Catalog

namespace Talmud.SeedDespiteIntention
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 4:4:5.
MODELING: Use Jeremiah’s attribution to Eliezer for the three kinds planted as greens. Base counts liable units of produce, without computing the tithe amount. -/

def ruling (reporter teacher : Person) (s b : Nat) := reporter=«rabbi-yirmeyah» ∧ teacher=Person.eliezer ∧ b=s

theorem obscuredDifference (seeds : Nat) (greens : Nat) (base : Nat) : ruling «rabbi-yirmeyah» Person.eliezer seeds base → (base=greens ↔ seeds=greens) := by
  unfold ruling at *
  grind

theorem mixedHarvest (seeds : Nat) (greens : Nat) (base : Nat) : ruling «rabbi-yirmeyah» Person.eliezer seeds base → ∀ n : Nat, base<n → (n≤greens+seeds ↔ n-base≤greens) := by
  unfold ruling at *
  grind

end Talmud.SeedDespiteIntention
