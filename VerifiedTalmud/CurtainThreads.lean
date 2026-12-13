import VerifiedTalmud.Catalog

namespace Talmud.CurtainThreads
open Catalog

/- SOURCE: Jerusalem Shekalim 8:2:1–4.
MODELING: Shimon son of the deputy reports twenty-four threads
per strand, with seventy-two strands. The parallel readings change
the number per strand. Hold the strand count fixed for comparison.
Use no inference from the separately disputed cost figure. -/

def reported (source : Person) (strands total : Nat) :=
  source = «rabbi-shimon-b-the-assistant-chief-of-priests» ∧ total = 24*strands

def alternative (strands total : Nat) :=
  total = 32*strands ∨ total = 48*strands

theorem distinct (s n : Nat) (h : reported «rabbi-shimon-b-the-assistant-chief-of-priests» s n) :
    alternative s n ↔ s = 0 := by
  unfold alternative
  unfold reported at h
  omega

theorem ambiguousCount (n : Nat) :
    ((∃ s, reported «rabbi-shimon-b-the-assistant-chief-of-priests» s n) ∧
      ∃ t, n = 32*t) ↔ 96 ∣ n := by
  constructor
  · rintro ⟨⟨s,_,a⟩,⟨t,b⟩⟩
    omega
  · rintro ⟨d,rfl⟩
    exact ⟨⟨4*d,rfl,by omega⟩,3*d,by omega⟩

theorem doubled (s n : Nat) :
    reported «rabbi-shimon-b-the-assistant-chief-of-priests» (2*s) n ↔ n = 48*s := by
  simp [reported]
  omega

theorem recordedSize (n : Nat)
    (h : reported «rabbi-shimon-b-the-assistant-chief-of-priests» 72 n) :
    n = 1728 ∧ (∀ m, alternative 72 m → m - n = 576 ∨ m - n = 1728) := by
  unfold reported at h
  unfold alternative
  constructor <;> intros <;> omega

def paired (a b : Person) (embroidery woven : Nat) :=
  a = «rabbi-yehudah-b-ilai» ∧ b = «rabbi-nehemiyah» ∧
    ((embroidery = 2 ∧ woven = 1) ∨ (embroidery = 1 ∧ woven = 2))

theorem faceCount (e w : Nat) :
    paired «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» e w ↔
      0 < e ∧ 0 < w ∧ e+w = 3 := by
  simp [paired]
  omega

end Talmud.CurtainThreads
