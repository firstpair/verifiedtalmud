import VerifiedTalmud.Catalog
/-! 10b:14–15. Forward means nursing followed by pregnancy. Hold the other counting requirements fixed. The reverse direction crosses birth. Treat the one-direction reading as dropping the reverse claim. The other answers allow a dry birth or distinguish the two kinds of blood. -/
namespace Talmud.CountingAcrossTheBirth
open Catalog

def paragraph14 : List String := ["בשלמא", "ימי", "עיבורה", "עולין", "לה", "לימי", "מניקותה", "משכחת", "לה", "דקמניקה", "ואזלא", "ומיעברה", "אלא", "ימי", "מניקותה", "עולין", "לה", "לימי", "עיבורה", "היכי", "משכחת", "לה"]
def paragraph15 : List String := ["איבעית", "אימא", "בלידה", "יבשתא", "ואיבעית", "אימא", "דם", "נדה", "לחוד", "ודם", "לידה", "לחוד", "ואיבעית", "אימא", "תני", "חדא"]

def words : List String := paragraph14 ++ paragraph15
abbrev joins1969 (forward onlyForward dry separate : Bool) := forward || (!onlyForward && (dry || separate))

theorem textualCase (o d s : Bool) :
    ((words.drop 9).take 3 = ["דקמניקה", "ואזלא", "ומיעברה"]) ∧
    (joins1969 true o d s ≠ joins1969 false o d s ↔ o = true ∨ (d = false ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> cases s <;> decide

theorem consequence (o d : Bool) :
    ((words.drop 22).take 16 = ["איבעית", "אימא", "בלידה", "יבשתא", "ואיבעית", "אימא", "דם", "נדה", "לחוד", "ודם", "לידה", "לחוד", "ואיבעית", "אימא", "תני", "חדא"]) ∧
    (joins1969 false o d true ≠ joins1969 false o d false ↔ o = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.CountingAcrossTheBirth
