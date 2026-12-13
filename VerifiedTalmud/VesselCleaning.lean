import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 88a:12. Rabban Shimon ben Gamliel reverses the two cleaning frequencies.
MODEL: Use the ordinary later tannaitic attribution. Compare complete thirty-day and twelve-month periods separately, without converting months to days. Count one vessel per seller.
-/
namespace Talmud.VesselCleaning
open Catalog

def count (v : Option Person) (wholesaler : Bool) (short long : Nat) :=
  if (v=some «rabban-shimon-b-gamliel-(ii)» ↔ wholesaler=true) then long else short

theorem pair (a b : Nat) :
    count (some «rabban-shimon-b-gamliel-(ii)») true a b + count (some «rabban-shimon-b-gamliel-(ii)») false a b = count none true a b + count none false a b := by
  simp [count]; omega

theorem skew (a b : Nat) :
    2*count (some «rabban-shimon-b-gamliel-(ii)») true a b + count (some «rabban-shimon-b-gamliel-(ii)») false a b < 2*count none true a b + count none false a b ↔ b<a := by
  simp [count]; omega

end Talmud.VesselCleaning
