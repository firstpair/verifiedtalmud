import VerifiedTalmud.Catalog
/-! SOURCE Bava Kamma 14b:12–15. MODELING Rav Yehuda bar Ḥinnana poses the conflict over collection from land or movables to Rav Huna son of Rav Yehoshua. Take death as a strict cutoff for the special movable-property case with heirs. Collection itself is later. -/
namespace Talmud.SeizureTime
open Catalog

def exceptionFor (speaker source : Person) (t death court : Nat) :=
  speaker = «rava» ∧ source = «rav-nachman-b-yaakov» ∧ t < death ∧ death ≤ court
def challenge (asker addressee : Person) :=
  asker = «rebbi-jehudah-b-hananiah» ∧ addressee = «rav-huna-b-r-yehoshua»

theorem oneEarlier (t d c : Nat) (hc : d ≤ c) :
    challenge «rebbi-jehudah-b-hananiah» «rav-huna-b-r-yehoshua» ∧
    (exceptionFor «rava» «rav-nachman-b-yaakov» t d c ∧ ¬exceptionFor «rava» «rav-nachman-b-yaakov» (t+1) d c ↔ t+1 = d) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  simp only [exceptionFor,true_and]
  omega
theorem laterCourt (t d c c' : Nat) (h : exceptionFor «rava» «rav-nachman-b-yaakov» t d c) (le : c ≤ c') :
    exceptionFor «rava» «rav-nachman-b-yaakov» t d c' := ⟨rfl,rfl,h.2.2.1,Nat.le_trans h.2.2.2 le⟩
theorem priorToCourt : ∃ t d c, d < t ∧ t < c ∧ ¬exceptionFor «rava» «rav-nachman-b-yaakov» t d c :=
  ⟨2,1,3,by decide,by decide,fun h => by have := h.2.2.1; omega⟩

end Talmud.SeizureTime
