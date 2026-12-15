import VerifiedTalmud.Catalog
/-! 91a:1–3. The first flag says the person can eat an olive’s bulk, the second that he is registered with a group of others. The sick, the old and the like are included only with others, never alone. Those disqualified after the slaughter are exempt, except the one clearing a collapsed heap, who was impure from the start. -/
namespace Talmud.ThoseWhoCanEatAnOlivesBulk
open Catalog

def paragraph1 : List String := ["והמפקח", "את", "הגל", "וכן", "מי", "שהבטיחוהו", "להוציאו", "מבית", "האסורים", "והחולה", "והזקן", "שהן", "יכולין", "לאכול", "כזית", "שוחטין", "עליהן"]
def paragraph2 : List String := ["על", "כולם", "אין", "שוחטין", "עליהן", "בפני", "עצמן", "שמא", "יביאו", "את", "הפסח", "לידי", "פסול"]
def paragraph3 : List String := ["לפיכך", "אם", "אירע", "בהן", "פסול", "פטורין", "מלעשות", "פסח", "שני", "חוץ", "מן", "המפקח", "בגל", "שהוא", "טמא", "מתחלתו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev slaughterFor (canEatOlive withGroup : Bool) : Bool := canEatOlive && withGroup
abbrev secondPesachExempt (disqualifiedLater impureFromStart : Bool) : Bool := disqualifiedLater && !impureFromStart

theorem textualCase (c g : Bool) :
    ((words.drop 11).take 6 = ["שהן", "יכולין", "לאכול", "כזית", "שוחטין", "עליהן"]) ∧
    (slaughterFor c g = true ↔ c = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

theorem consequence  :
    ((words.drop 35).take 10 = ["פטורין", "מלעשות", "פסח", "שני", "חוץ", "מן", "המפקח", "בגל", "שהוא", "טמא"]) ∧
    (secondPesachExempt true false = true ∧ secondPesachExempt true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThoseWhoCanEatAnOlivesBulk
