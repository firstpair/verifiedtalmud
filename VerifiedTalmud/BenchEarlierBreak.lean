import VerifiedTalmud.Catalog
/-! 10b:2–7. SOURCE proposed acceleration from two hours to one. MODELING compare an intended departure with two break times on one scale. This tests the timing argument only, before the counterargument about joint loading. -/
namespace Talmud.BenchEarlierBreak
open Catalog

def lostWindow (speaker : Person) (early late leave : Nat) :=
  speaker = «rav-pappa» ∧ early ≤ leave ∧ leave < late

theorem possible (a b : Nat) : (∃ d, lostWindow «rav-pappa» a b d) ↔ a < b := by
  constructor
  · rintro ⟨d,_,h,k⟩
    omega
  · exact fun e => ⟨a,rfl,Nat.le_refl _,e⟩

theorem split (a b c d : Nat) (h : a ≤ b) (k : b ≤ c) :
    lostWindow «rav-pappa» a c d ↔ lostWindow «rav-pappa» a b d ∨ lostWindow «rav-pappa» b c d := by
  simp [lostWindow]
  omega

theorem hourUnits (d : Nat) : lostWindow «rav-pappa» 1 2 d ↔ d = 1 := by
  simp [lostWindow]
  omega

end Talmud.BenchEarlierBreak
