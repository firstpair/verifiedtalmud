import VerifiedTalmud.Catalog
/-! 103b:1, 103b:6. Record the unresolved cases independently. For any chosen layout and any proposed answers, one can change just that answer without changing the others. The passage chooses no assignment. The first and last clauses suggest opposing defaults. Express the absolute discrepancy per sea in sixteenths of a kav. The mishna alone cannot choose the default. -/
namespace Talmud.RockPatternsAndUnqualifiedMeasures
open Catalog

def paragraph1 : List String := ["כשיר", "מהו", "כשורה", "מהו", "איצטדינין", "מהו", "דרך", "עקלתון", "מהו", "תיקו"]
def paragraph6 : List String := ["גמ׳", "איבעיא", "להו", "בית", "כור", "סתמא", "מאי", "תא", "שמע", "בית", "כור", "עפר", "אני", "מוכר", "לך", "מדה", "בחבל"]
def context103ap11 : List String := ["בעי", "רבי", "ירמיה"]
def context104ap1 : List String := ["פחות", "כל", "שהוא", "ינכה", "יתר", "כל", "שהוא", "יחזיר", "הא", "סתמא", "כהן", "חסר", "הן", "יתר", "דמי"]
def context104ap2 : List String := ["אימא", "סיפא", "ואם", "אמר", "לו", "הן", "חסר", "הן", "יתר", "אפילו", "פיחת", "רובע", "לסאה", "או", "הותיר", "רובע", "לסאה", "הגיעו", "הא", "סתמא", "כמדה", "בחבל", "דמי", "אלא", "מהא", "ליכא", "למשמע", "מינה"]
def words : List String := paragraph1 ++ paragraph6

inductive Layout where
  | ring | row | angle | bentPath
  deriving DecidableEq
def included (answer : Layout → Bool) (x : Layout) := answer x
def requiresAdjustment (precise : Bool) (gap : Nat) := if precise then 0 < gap else 4 < gap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context103ap11.drop 0).take 3 = ["בעי", "רבי", "ירמיה"]) else
  false

theorem layouts (ans : Layout → Bool) (x : Layout) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 10 = ["כשיר", "מהו", "כשורה", "מהו", "איצטדינין", "מהו", "דרך", "עקלתון", "מהו", "תיקו"]) ∧
    (∃ other : Layout → Bool, included other x ≠ included ans x ∧ ∀ y, y ≠ x → included other y = included ans y) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun y => if y = x then !(ans y) else ans y, ?_, ?_⟩
  · simp [included]
  · intro y h
    simp [included, h]

theorem silence (d : Nat) :
    ((context104ap1.drop 8).take 7 = ["הא", "סתמא", "כהן", "חסר", "הן", "יתר", "דמי"] ∧
     (context104ap2.drop 18).take 5 = ["הא", "סתמא", "כמדה", "בחבל", "דמי"] ∧
     (words.drop 11).take 6 = ["איבעיא", "להו", "בית", "כור", "סתמא", "מאי"] ∧
     (words.drop 25).take 2 = ["מדה", "בחבל"]) ∧
    ((¬ (requiresAdjustment true d ↔ requiresAdjustment false d)) ↔ 0 < d ∧ d ≤ 4) := by
  refine ⟨by decide, ?_⟩
  simp [requiresAdjustment] <;> omega

end Talmud.RockPatternsAndUnqualifiedMeasures
