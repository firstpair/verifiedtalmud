import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:2:4. The account dates the loss of one jurisdiction forty years before the destruction and the other to the time of Rabbi Shimon ben Yoḥai.
MODEL: Use signed annual offsets. Treat the later loss as an unknown nonnegative date and exclude the endpoint.
-/
namespace Talmud.JurisdictionInterval
open Catalog

def test (v : Person) (later year : Int) := v=«shimon-bar-yochai» ∧ -40≤year ∧ year<later

theorem minimum (d : Int) (h : d≥0) :
    (∀ y : Int, -40≤y → y<0 → test «shimon-bar-yochai» d y) ∧ d-(-40)≥40 := by
  constructor
  · intro y p q; exact ⟨rfl,p,by omega⟩
  · omega

theorem uncertain (a b y : Int) (h : 0≤a) :
    test «shimon-bar-yochai» b y ∧ ¬test «shimon-bar-yochai» a y ↔ a≤y ∧ y<b := by
  simp [test] at * <;> omega

end Talmud.JurisdictionInterval
