import VerifiedTalmud.Catalog
/-! 3b:9. EXEGESIS Rav Dimi’s two readings of “to do” and “to atone.” -/
namespace Talmud.InaugurationReadings
open Catalog

inductive Phrase where | doing | atoning deriving DecidableEq
inductive Rite where | heifer | day deriving DecidableEq
def target (p : Person) (w : Phrase) :=
  if p = «rabbi-yehoshua-b-levi» ∧ w = .doing then Rite.heifer else .day

theorem difference (w : Phrase) : target «rabbi-yehoshua-b-levi» w ≠ target «rabbi-yochanan-b-napacha» w ↔ w = .doing := by
  cases w <;> decide

theorem image (r : Rite) :
    ((∃ w, target «rabbi-yochanan-b-napacha» w = r) ↔ r = .day) ∧ (∃ w, target «rabbi-yehoshua-b-levi» w = r) := by
  constructor
  · constructor
    · rintro ⟨w,rfl⟩; cases w <;> decide
    · rintro rfl; exact ⟨.atoning,by decide⟩
  · cases r
    · exact ⟨.doing,by decide⟩
    · exact ⟨.atoning,by decide⟩

theorem single (a b : Phrase) :
    target «rabbi-yochanan-b-napacha» a = target «rabbi-yochanan-b-napacha» b ∧ (target «rabbi-yehoshua-b-levi» a = target «rabbi-yehoshua-b-levi» b ↔ a = b) := by
  cases a <;> cases b <;> decide

end Talmud.InaugurationReadings
