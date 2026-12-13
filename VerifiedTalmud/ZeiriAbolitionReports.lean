import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 22a:15. Two versions of Zeiri’s report connect abolition to immersion for study or to handwashing at prayer time.
MODEL: Test each proposed reading against the corresponding support only. The handwashing argument concerns delaying prayer to search for water. These alternatives need not contradict one another.
-/
namespace Talmud.ZeiriAbolitionReports
open Catalog

def test (v : Person) (i h p : Prop) := v=«zeiri» ∧ ((i → h) ∧ (¬i → p))

theorem criterion (h p : Prop) :
    test «zeiri» True h p ∧ ¬test «zeiri» False h p ↔ h ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (h p : Prop) :
    (∀ i : Prop, test «zeiri» i h p) ↔ h ∧ p := by
  constructor
  · intro q
    exact ⟨(q True).2.1 trivial,(q False).2.2 id⟩
  · rintro ⟨h,p⟩ i
    exact ⟨rfl,fun _ => h,fun _ => p⟩

end Talmud.ZeiriAbolitionReports
