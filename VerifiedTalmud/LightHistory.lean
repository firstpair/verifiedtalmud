import VerifiedTalmud.Catalog
/-! Jerusalem Megillah 4:7:1–2. First inference about having seen
light, before the dark-house discussion. Restrict to otherwise eligible
blind adults. The exile test here varies only this one status. -/
namespace Talmud.LightHistory
open Catalog
def leads (p : Option Person) (history : Nat → Prop) :=
  p = none ∨ (p = some «rabbi-yehudah-b-ilai» ∧ ∃ n, history n)

theorem gap (h : Nat → Prop) :
    (leads none h ∧ ¬ leads (some «rabbi-yehudah-b-ilai») h) ↔ ∀ n, ¬ h n := by
  simp [leads]

theorem preserve (h k : Nat → Prop) (a : ∀ i, h i → k i)
    (e : leads (some «rabbi-yehudah-b-ilai») h) : leads (some «rabbi-yehudah-b-ilai») k := by
  simp [leads] at *
  exact e.imp a

theorem joined (a b : Nat → Prop) :
    leads (some «rabbi-yehudah-b-ilai») (fun n => a n ∨ b n) ↔
    leads (some «rabbi-yehudah-b-ilai») a ∨ leads (some «rabbi-yehudah-b-ilai») b := by
  simp [leads,exists_or]

theorem finite_window (bound : Nat) :
    ∃ h k, (∀ i, i ≤ bound → (h i ↔ k i)) ∧
      leads (some «rabbi-yehudah-b-ilai») h ∧ ¬ leads (some «rabbi-yehudah-b-ilai») k := by
  refine ⟨fun n => n = bound+1,fun _ => False,?_⟩
  simp [leads]; omega

def exiled (p : Person) (blind : Prop) := p = «rabbi-meir» ∨ ¬ blind

theorem two_contexts (h : Nat → Prop) :
    (leads (some «rabbi-yehudah-b-ilai») h ↔ exiled «rabbi-yehudah-b-ilai» True) ↔
      ∀ n, ¬ h n := by
  simp [leads,exiled,«rabbi-yehudah-b-ilai»,«rabbi-meir»]

theorem either_answer (h : Nat → Prop) :
    (leads (some «rabbi-yehudah-b-ilai») h ↔ exiled «rabbi-meir» True) ↔
    ¬ (leads (some «rabbi-yehudah-b-ilai») h ↔ exiled «rabbi-yehudah-b-ilai» True) := by
  simp [exiled,«rabbi-yehudah-b-ilai»,«rabbi-meir»]
end Talmud.LightHistory
