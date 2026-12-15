import VerifiedTalmud.Catalog
/-! 4b:4. The flags describe inclusion in the two obligations under the cited reading. Apply the negative clause with entry excluded as in the teaching. -/
namespace Talmud.EntryAndBringingAtTheFestival
open Catalog

def words : List String := ["ת\"ר", "טמא", "פטור", "מן", "הראייה", "דכתיב", "ובאת", "שמה", "והבאתם", "שמה", "כל", "שישנו", "בביאה", "ישנו", "בהבאה", "וכל", "שאינו", "בביאה", "אינו", "בהבאה"]

abbrev conforms78 (entry bringing : Bool) := (!entry || bringing) && (entry || !bringing)

theorem textualCase (e b : Bool) :
    ((words.drop 10).take 10 = ["כל", "שישנו", "בביאה", "ישנו", "בהבאה", "וכל", "שאינו", "בביאה", "אינו", "בהבאה"]) ∧
    (conforms78 e b = true ↔ e = b) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 1).take 4 = ["טמא", "פטור", "מן", "הראייה"] ∧
     (words.drop 15).take 5 = ["וכל", "שאינו", "בביאה", "אינו", "בהבאה"]) ∧
    (conforms78 false b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.EntryAndBringingAtTheFestival
