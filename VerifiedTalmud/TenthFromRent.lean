import VerifiedTalmud.Catalog

namespace Talmud.TenthFromRent
open Catalog

/- SOURCE: Ketubot 69a:14.
MODELING: Test Ashi's reported inclusion of rent by comparing exact tenths of the two bases. Hold remaining assets constant. -/

def bare (land : Nat) (baseAward : Nat) := 10*baseAward=land

def withRent (p : Person) (land : Nat) (rent : Nat) (expanded : Nat) := p=«rav-ashi» ∧ 10*expanded=land+rent

theorem differenceIdentifiesRent (land : Nat) (rent : Nat) (baseAward : Nat) (expanded : Nat) : bare land baseAward → withRent «rav-ashi» land rent expanded → 10*(expanded-baseAward)=rent := by
  unfold bare withRent at *
  grind

theorem detectableAddition (land : Nat) (rent : Nat) (baseAward : Nat) (expanded : Nat) : bare land baseAward → withRent «rav-ashi» land rent expanded → 0<rent → baseAward<expanded ∧ 10≤rent := by
  unfold bare withRent at *
  grind

end Talmud.TenthFromRent
