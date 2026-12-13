import VerifiedTalmud.Catalog

namespace Talmud.MaternalPassage
open Catalog

/- SOURCE: Niddah 44a:18.
MODELING: Sheshet’s succession argument requires a born heir to survive the mother. This is a conditional ordering of events without biological assumptions. -/

def maternalPassage (p : Person) (born : Nat) (mother : Nat) (child : Nat) := p=«rav-sheshet» ∧ (born≤mother ∧ mother<child)

theorem criterion (born : Nat) (mother : Nat) (child : Nat) (h : maternalPassage «rav-sheshet» born mother child) : born+1≤child := by
  unfold maternalPassage at *
  grind

theorem consequence (born : Nat) (mother : Nat) (child : Nat) (h : child=born+1) : maternalPassage «rav-sheshet» born mother child ↔ mother=born := by
  unfold maternalPassage at *
  grind

end Talmud.MaternalPassage
