import VerifiedTalmud.Catalog

namespace Talmud.SinaiContinuity
open Catalog

/- SOURCE: Chagigah 6b:3–5.
MODELING: Test Akiva's continuity reading against a denial scoped to the wider people, distinguishing the tribe of Levi. Treat the two groups as exhaustive for actual performance. -/

def akivaCase (p : Person) (sinai : Prop) (continuous : Prop) (levites : Prop) (others : Prop) := p=Person.akiva ∧ sinai ∧ continuous ∧ (continuous → levites ∨ others)

def denial (others : Prop) := ¬others

theorem requiredException (sinai : Prop) (continuous : Prop) (levites : Prop) (others : Prop) : akivaCase Person.akiva sinai continuous levites others → denial others → levites := by
  unfold akivaCase denial at *
  grind

theorem scopeOfDenial (levites : Prop) (others : Prop) : denial others → levites → akivaCase Person.akiva True True levites others ∧ ¬akivaCase Person.akiva True False levites others := by
  unfold akivaCase denial at *
  grind

end Talmud.SinaiContinuity
