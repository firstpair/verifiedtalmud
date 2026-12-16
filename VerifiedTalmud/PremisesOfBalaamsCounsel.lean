import VerifiedTalmud.Catalog
/-! 106a:8. The preceding verse identifies Balaam as speaker. He contrasts a religious prohibition with a desire for linen. Both premises are reported claims. The paragraph reports advice. The two stated premises alone are compatible with either response by its audience. -/
namespace Talmud.PremisesOfBalaamsCounsel
open Catalog

def words : List String := ["אמר", "להם", "אלהיהם", "של", "אלו", "שונא", "זימה", "הוא", "והם", "מתאוים", "לכלי", "פשתן", "בוא", "ואשיאך", "עצה", "עשה", "להן", "קלעים", "והושיב", "בהן", "זונות", "זקינה", "מבחוץ", "וילדה", "מבפנים", "וימכרו", "להן", "כלי", "פשתן"]

abbrev premises829 (norm demand : Bool) := norm && demand

def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((words.drop 0).take 2 = ["אמר", "להם"]) else
  false

theorem textualCase (n d : Bool) :
    (inPassage «balaam» = true ∧
     (words.drop 0).take 12 = ["אמר", "להם", "אלהיהם", "של", "אלו", "שונא", "זימה", "הוא", "והם", "מתאוים", "לכלי", "פשתן"]) ∧
    (premises829 n d = true ↔ n = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases d <;> decide

theorem consequence  :
    (inPassage «balaam» = true ∧
     (words.drop 12).take 3 = ["בוא", "ואשיאך", "עצה"]) ∧
    (∀ accepted : Bool, ∃ n d : Bool, premises829 n d = true ∧ (accepted = true ∨ accepted = false)) := by
  refine ⟨by decide, ?_⟩
  intro a
  exact ⟨true,true,rfl,by cases a <;> decide⟩

end Talmud.PremisesOfBalaamsCounsel
