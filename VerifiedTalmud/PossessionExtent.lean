import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 27b:1-4. Shmuel links ten fields by one act. Two versions of Rav Aḥa’s animal comparison change the scope of the words of transfer.
MODEL: Unit-priced fields, at most ten. Treat the two bridle examples separately from the limits of the land analogy.
-/
namespace Talmud.PossessionExtent
open Catalog

def test (v : Person) (paid : Nat) (specific : Prop) [Decidable specific] := if v=«shmuel-(amora)» then min paid 10 else if v=«rav-aha-b-rav-iqa» ∧ specific then 1 else 10

theorem analogy (p : Nat) :
    test «shmuel-(amora)» p False = test «rav-aha-b-rav-iqa» 10 False ↔ 10≤p := by
  simp [test,«shmuel-(amora)»,«rav-aha-b-rav-iqa»] at * <;> omega

theorem specificity (p : Nat) :
    test «shmuel-(amora)» p False = test «rav-aha-b-rav-iqa» 10 True ↔ p=1 := by
  simp [test,«shmuel-(amora)»,«rav-aha-b-rav-iqa»] at * <;> omega

end Talmud.PossessionExtent
