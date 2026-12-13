import VerifiedTalmud.Catalog

namespace Talmud.TempleVoices
open Catalog
set_option autoImplicit false

/-! A paired cymbal counts as one musical unit. No claim of one
performer per instrument or of a fixed ensemble above the minima. -/
def reports (chain : List Person) (n : Nat) :=
  (chain = [«rav-huna»] ∨ chain = [«rav-zavdi», «rav-huna»]) ∧ 2 ≤ n ∧ n ≤ 120

theorem both_chains (start added : Nat) (h : 2 ≤ start) :
    (reports [«rav-huna»] start ∧
      reports [«rav-zavdi», «rav-huna»] (start+added)) ↔
    start + added ≤ 120 := by
  simp [reports]
  omega

theorem no_unique_chain (n : Nat) (h : reports [«rav-huna»] n) :
    ∃ c, c ≠ [«rav-huna»] ∧ reports c n :=
  ⟨[«rav-zavdi»,«rav-huna»], by decide, Or.inr rfl, h.2⟩

def ensemble (harps lyres : Nat) := 9 ≤ harps ∧ 2 ≤ lyres

theorem minimum_unique (a b : Nat) (h : ensemble a b) :
    a+b+1 ≤ 12 ↔ a = 9 ∧ b = 2 := by
  unfold ensemble at h
  omega

theorem misleading_headcount (adult minor : Nat) :
    (12 ≤ adult + minor ∧ ¬12 ≤ adult) ↔ 0 < 12-adult ∧ 12-adult ≤ minor := by
  omega

end Talmud.TempleVoices
