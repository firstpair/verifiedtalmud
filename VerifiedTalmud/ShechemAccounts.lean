import VerifiedTalmud.Catalog
/-! SOURCE Sanhedrin 102a:6. MODELING Index the three events in Yose’s teaching by their personal references. David stands for the dynasty, not an eyewitness. -/
namespace Talmud.ShechemAccounts
open Catalog

def passage : List String := ["בשכם", "עינו", "את", "דינה", "בשכם", "מכרו", "אחיו", "את", "יוסף", "בשכם", "נחלקה", "מלכות", "בית", "דוד"]

inductive Event where | dinahCase | sale | division
open Event
def entry (p : Person) (e : Event) :=
  p = «dinah» ∧ e = dinahCase ∨ p = «joseph» ∧ e = sale ∨ p = «king-david» ∧ e = division
theorem exclude (p : Person) (e : Event) (h : entry p e) :
    e ≠ sale ∧ e ≠ division ↔ p = «dinah» := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [show «joseph» ≠ «dinah» by decide, show «king-david» ≠ «dinah» by decide]
theorem onlyDynasty (p : Person) : entry p division ↔ p = «king-david» := by simp [entry]
theorem distinct (e : Event) : ¬entry «rehoboam» e := by
  simp [entry,show «rehoboam» ≠ «dinah» by decide,show «rehoboam» ≠ «joseph» by decide,show «rehoboam» ≠ «king-david» by decide]
theorem repeated : (passage.filter (· == "בשכם")).length = 3 ∧
    passage[3]? = some "דינה" ∧ passage[8]? = some "יוסף" ∧ passage[13]? = some "דוד" := by decide

end Talmud.ShechemAccounts
