import VerifiedTalmud.Catalog
import VerifiedTalmud.KalVachomer

/-!
SOURCE: Bava Kamma 25a:4. Tarfon applies the cap unless it defeats the inference, distinguishing Miriam from damage in 25a:3–5.
MODEL: Vary the prior baseline alone, keeping proposed result and cap fixed.
-/
namespace Talmud.DayoDiscontinuity
open Catalog

open KalVachomer

def result (v : Person) (base raw cap : Nat) :=
  if v = «rabbi-tarfon» then tarfon ⟨base,raw,cap⟩ else sages ⟨base,raw,cap⟩

theorem boundary (base raw cap : Nat) (h : base < raw) :
    result «rabbi-tarfon» base raw cap < result «rabbi-tarfon» (base+1) raw cap
      ↔ base+1 = cap ∧ cap < raw := by
  simp [result,tarfon,Defeated]
  split <;> split <;> omega

theorem jump (n k : Nat) :
    result «rabbi-tarfon» (n+1) (n+1+k) (n+1) -
      result «rabbi-tarfon» n (n+1+k) (n+1) = k := by
  simp [result,tarfon,Defeated]
  split <;> omega

end Talmud.DayoDiscontinuity
