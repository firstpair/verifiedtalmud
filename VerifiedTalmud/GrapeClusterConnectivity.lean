import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:1:11. Rabbi Ishmael son of Rabbi Yose transmits his father’s single ripe berry rule as an objection to exempting mixed fruit.
MODEL: For a single bunch with one ripe and n other berries, compare the connected count for tithes to the count under independent ripeness when r of the other berries have ripened. Do not apply the analogy automatically to dates.
-/
namespace Talmud.GrapeClusterConnectivity
open Catalog

def test (v w : Person) (n r c : Nat) := v=«rabbi-yishmael-b-yose» ∧ w=«rabbi-yose-b-chalafta» ∧ (r≤n ∧ c=n+1)

theorem criterion (n r c : Nat) (h : test «rabbi-yishmael-b-yose» «rabbi-yose-b-chalafta» n r c) :
    c-(r+1)=n-r ∧ (r+1<c ↔ r<n) := by
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (n r c : Nat) (h : test «rabbi-yishmael-b-yose» «rabbi-yose-b-chalafta» n r c) :
    r+1<c-(r+1) ↔ 2*r+1<n := by
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.GrapeClusterConnectivity
