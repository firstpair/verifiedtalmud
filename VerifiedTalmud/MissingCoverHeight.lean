import VerifiedTalmud.Catalog

namespace Talmud.MissingCoverHeight
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 1:1:6.
MODELING: Hananiah bar Samuel notes the missing height. Test the frame analogy against the minimal wreath possibility in integral subdivisions of a handbreadth, on a nine handbreadth Ark. -/

def candidate (p : Person) (unit : Nat) (cover : Nat) := p=«rebbi-hananiah-b-samuel» ∧ 0<cover ∧ cover≤unit

theorem tenThreshold (unit : Nat) (cover : Nat) : candidate «rebbi-hananiah-b-samuel» unit cover → (10*unit≤9*unit+cover ↔ cover=unit) := by
  unfold candidate at *
  grind

theorem thinCountermodel (unit : Nat) : 1<unit → candidate «rebbi-hananiah-b-samuel» unit 1 ∧ 9*unit+1<10*unit := by
  unfold candidate at *
  grind

end Talmud.MissingCoverHeight
