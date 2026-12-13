import VerifiedTalmud.Catalog
import VerifiedTalmud.PropheticHeading
/-! Pesachim 87a:12 compared with 87b:11. Use the two actual
quotations. The two spellings of Uzziah have one local interpretation.
The list of prophets specifies the scope of “first” rather than a complete
chronology of all prophets. -/
namespace Talmud.HoseaContemporaries
open Catalog

def kings : List String := ["עוזיהו", "יותם", "אחז", "יחזקיה"]
def prophets : List String := ["הושע", "ישעיה", "עמוס", "ומיכה"]

def cohort := [«hoshea-(the-prophet)»,«isaiah»,«amos»,«micah»]
def beforeAll (p : Person) (group : List Person) := group.head? = some p
theorem restricted (p : Person) : beforeAll p cohort ↔ p = «hoshea-(the-prophet)» := by
  simp [beforeAll,cohort,eq_comm]
theorem earlier : beforeAll «hoshea-(the-prophet)» cohort ∧ ¬beforeAll «hoshea-(the-prophet)» («moses» :: cohort) := by
  simp [beforeAll,cohort,show «moses» ≠ «hoshea-(the-prophet)» by decide]
theorem number : cohort.Nodup ∧ cohort.length = PropheticHeading.judah.length ∧
    cohort.length = prophets.length := by decide
theorem variant : kings.head? ≠ PropheticHeading.headingWords.head? ∧
    kings.tail = (PropheticHeading.headingWords.take 4).tail := by decide
def normalize (w : String) := if w = "עוזיהו" then "עוזיה" else w
theorem aligned : kings.map normalize = PropheticHeading.headingWords.take 4 := by decide
theorem noKings (p : Person) (h : p ∈ cohort) : p ∉ PropheticHeading.judah := by
  simp [cohort] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

end Talmud.HoseaContemporaries
