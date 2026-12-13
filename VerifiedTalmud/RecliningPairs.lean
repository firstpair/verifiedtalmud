import VerifiedTalmud.Catalog
/-! Pesachim 108a:6–8. Two resolutions of the reports in Rav Nahman's
name, without assigning a preference to him. MODEL: a schedule is the
set of cups for which one reclines. Only positive requirements bind. -/
namespace Talmud.RecliningPairs
open Catalog
abbrev Cup := Fin 4
def need (p : Person) (first : Bool) (c : Cup) :=
  p = «rav-nachman-b-yaakov» ∧ (first = true ↔ c.val < 2)
def covers (p : Person) (first : Bool) (s : Cup → Prop) :=
  ∀ c, need p first c → s c

theorem complement (c : Cup) :
    need «rav-nachman-b-yaakov» true c ↔ ¬ need «rav-nachman-b-yaakov» false c := by
  simp [need]

theorem opposite (c : Cup) (b : Bool) :
    need «rav-nachman-b-yaakov» b c ↔ ¬ need «rav-nachman-b-yaakov» b ⟨3-c.val,by omega⟩ := by
  cases b <;> simp [need] <;> omega

theorem recover (c : Cup) (b d : Bool) :
    (need «rav-nachman-b-yaakov» b c ↔ need «rav-nachman-b-yaakov» d c) ↔ b = d := by
  cases b <;> cases d <;> simp [need] <;> omega

theorem pair (c d : Cup) :
    (∀ b, need «rav-nachman-b-yaakov» b c ↔ need «rav-nachman-b-yaakov» b d) ↔
    c.val/2 = d.val/2 := by
  simp [need]; grind

theorem robust (s : Cup → Prop) :
    (∀ b, covers «rav-nachman-b-yaakov» b s) ↔ ∀ c, s c := by
  constructor
  · intro h c
    by_cases a : c.val < 2
    · exact h true c (by simp [need,a])
    · exact h false c (by simp [need,a])
  · exact fun h _ c _ => h c

theorem omission (c : Cup) (b : Bool) :
    covers «rav-nachman-b-yaakov» b (fun i => i ≠ c) ↔ need «rav-nachman-b-yaakov» (!b) c := by
  cases b <;> simp [covers,need] <;> grind

theorem crossing (c d : Cup) :
    (∃ b, covers «rav-nachman-b-yaakov» b (fun i => i ≠ c ∧ i ≠ d)) ↔
      c.val/2 = d.val/2 := by
  constructor
  · rintro ⟨b,h⟩
    have x := h c
    have y := h d
    cases b <;> simp [need] at x y <;> omega
  · intro h
    by_cases a : c.val < 2
    · exact ⟨false, fun i hi => by simp [need] at hi; grind⟩
    · exact ⟨true, fun i hi => by simp [need] at hi; grind⟩

theorem no_inference :
    ¬ ∃ b, ∀ c, need «rav-nachman-b-yaakov» b c := by
  rintro ⟨b,h⟩
  have := opposite 0 b
  exact (this.mp (h _)) (h _)
end Talmud.RecliningPairs
