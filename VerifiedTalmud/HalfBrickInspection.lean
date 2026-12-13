import VerifiedTalmud.Catalog

namespace Talmud.HalfBrickInspection
open Catalog

/- SOURCE: Shabbat 129a:23.
MODELING: Count Shmuel's reported wall in half-brick units, with a normalized remainder. Draw no medical inference. -/

def usual (p : Person) (whole : Nat) (half : Nat) := p=«shmuel-(amora)» ∧ 2*whole+half=15 ∧ half<2

theorem uniqueComposition (whole : Nat) (half : Nat) : usual «shmuel-(amora)» whole half ↔ whole=7 ∧ half=1 := by
  unfold usual at *
  grind

theorem whatWasMissing (whole : Nat) (half : Nat) (thickness : Nat) : usual «shmuel-(amora)» whole half → thickness+1=2*whole+half → thickness=2*whole ∧ ∀ n, thickness+2*n≠15 := by
  unfold usual at *
  grind

end Talmud.HalfBrickInspection
