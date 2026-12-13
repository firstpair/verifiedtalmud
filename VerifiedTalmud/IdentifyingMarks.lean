import VerifiedTalmud.Catalog

namespace Talmud.IdentifyingMarks
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 9:8:5.
MODELING: Restrict to the three reported signature marks of Abbahu, Hisda and Samuel. Count distinct represented signers, not instances of a signature. Assume reliable identification and one indicator per person. -/

def one (p : Person) (aleph : Nat) := p=«rabbi-abahu» ∧ aleph≤1

def two (p : Person) (samekh : Nat) := p=«rav-chisda» ∧ samekh≤1

def three (p : Person) (palm : Nat) := p=«shmuel-(amora)» ∧ palm≤1

def counted (aleph : Nat) (samekh : Nat) (palm : Nat) (total : Nat) := total=aleph+samekh+palm

theorem residualSigner (aleph : Nat) (samekh : Nat) (palm : Nat) (total : Nat) : one «rabbi-abahu» aleph → two «rav-chisda» samekh → three «shmuel-(amora)» palm → counted aleph samekh palm total → total=2 → aleph=0 ∨ samekh=0 → palm=1 := by
  unfold one two three counted at *
  grind

theorem lettersAlone (aleph : Nat) (samekh : Nat) (palm : Nat) (total : Nat) : one «rabbi-abahu» aleph → two «rav-chisda» samekh → three «shmuel-(amora)» palm → counted aleph samekh palm total → total=2 → (palm=0 ↔ aleph=1 ∧ samekh=1) := by
  unfold one two three counted at *
  grind

end Talmud.IdentifyingMarks
