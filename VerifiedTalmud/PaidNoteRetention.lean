import VerifiedTalmud.Catalog
/-! 78b:7. EXPLANATION Rav Yosef distinguishes the positions by whether a paid note may be kept. -/
namespace Talmud.PaidNoteRetention
open Catalog

def keep (p : Option Person) (paid : Bool) := paid = false ∨ p = some «rabbi-yehudah-b-ilai»
def liable (p : Option Person) (paid : Bool) := if p = none then paid = false else True

theorem correspondence (b : Bool) :
    (keep (some «rabbi-yehudah-b-ilai») b ↔ liable (some «rabbi-yehudah-b-ilai») b) ∧ (keep none b ↔ liable none b) := by
  simp [keep,liable]

theorem split (b : Bool) : (liable (some «rabbi-yehudah-b-ilai») b ∧ ¬liable none b) ↔ b = true := by
  simp [liable]

end Talmud.PaidNoteRetention
