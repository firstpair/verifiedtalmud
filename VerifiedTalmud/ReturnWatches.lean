import VerifiedTalmud.Catalog
/-! Jerusalem Taanit 4:2:8. Distribute twenty-four slots among
four returning watches. The later arrival of Yehoyariv is subordinated
to an existing watch rather than displacing it or adding slots. -/
namespace Talmud.ReturnWatches
open Catalog

def assigned (group : Person) (n extra : Nat) :=
  group = «yehoyariv» ∧ 4*(1+n)+extra = 24
theorem subordinate (e : Nat) : assigned «yehoyariv» 5 e ↔ e=0 := by
  simp [assigned]
theorem equalShare (n : Nat) : assigned «yehoyariv» n 0 ↔ n=5 := by
  simp [assigned]
  omega
theorem divisibility (n e : Nat) (h : assigned «yehoyariv» n e) : 4 ∣ e := by
  unfold assigned at h
  omega
theorem displacement (n e : Nat) (h : assigned «yehoyariv» n e) : 0 < e ↔ n < 5 := by
  unfold assigned at h
  omega

end Talmud.ReturnWatches
