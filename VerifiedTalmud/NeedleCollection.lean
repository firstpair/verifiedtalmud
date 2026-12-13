import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 30b:4-6. Rabbi Yonatan caps collection at inherited land. Rabbi Yoḥanan allows a larger recovery even from a tiny holding.
MODEL: Model the larger amount with repeated redemption of a fixed parcel as in the cited example, up to outstanding debt.
-/
namespace Talmud.NeedleCollection
open Catalog

def test (v : Person) (land rounds claim : Nat) := if v=«rabbi-yonatan» then claim≤land else claim≤land*rounds

theorem twice (l c : Nat) :
    (test «rabbi-yochanan-b-napacha» l 2 c ∧ ¬test «rabbi-yonatan» l 2 c) ↔ l<c ∧ c-l≤l := by
  simp [test,«rabbi-yonatan»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem empty (r c : Nat) :
    test «rabbi-yochanan-b-napacha» 0 r c ↔ c=0 := by
  simp [test,«rabbi-yonatan»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.NeedleCollection
