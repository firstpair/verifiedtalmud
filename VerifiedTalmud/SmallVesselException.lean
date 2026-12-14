import VerifiedTalmud.Catalog

namespace Talmud.SmallVesselException
open Catalog

/- SOURCE: Berakhot 23a:20.
MODELING: Take the dimensional interpretation from the translation. A small vessel is a counterexample to unrestricted size necessity. Do not choose between the named reporters. -/

def caseData (size : Nat) (unit : Nat) (protectedContents : Prop) := size<unit ∧ protectedContents

def necessity (size : Nat) (unit : Nat) (protectedContents : Prop) := protectedContents → unit≤size

theorem counterexample (size : Nat) (unit : Nat) (protectedContents : Prop) : caseData size unit protectedContents → ¬necessity size unit protectedContents := by
  unfold caseData necessity at *
  grind

theorem possibleRevisedMinimum (size : Nat) (unit : Nat) (protectedContents : Prop) : caseData size unit protectedContents → ∀ n : Nat, (protectedContents → n≤size) → n+(unit-size)≤unit := by
  unfold caseData at *
  grind

end Talmud.SmallVesselException
