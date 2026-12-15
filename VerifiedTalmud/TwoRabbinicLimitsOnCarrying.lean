import VerifiedTalmud.Catalog
/-! 67b:11–12. Take area in whole beit sea units and distance in cubits. Hold enclosure for residence false and consider this restriction alone. Separate internal movement from the stated crossing. The predicates record the two rules before any exception is applied. -/
namespace Talmud.TwoRabbinicLimitsOnCarrying
open Catalog

def paragraph11 : List String := ["רב", "אשי", "אמר", "לעולם", "ארישא", "הן", "אמרו", "והן", "אמרו"]
def paragraph12 : List String := ["הן", "אמרו", "קרפף", "יתר", "מבית", "סאתים", "שלא", "הוקף", "לדירה", "אין", "מטלטלין", "בו", "אלא", "בד'", "אמות", "והן", "אמרו", "אין", "מטלטלין", "מרשות", "היחיד", "לכרמלית"]

def words : List String := paragraph11 ++ paragraph12
abbrev withinLimit (area distance : Nat) (residential : Bool) : Prop := area ≤ 2 ∨ residential = true ∨ distance ≤ 4
abbrev crossingBar (privateOrigin karmelitDestination : Bool) := privateOrigin && karmelitDestination

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a d : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["רב", "אשי", "אמר", "לעולם", "ארישא"] ∧
     (words.drop 11).take 13 = ["קרפף", "יתר", "מבית", "סאתים", "שלא", "הוקף", "לדירה", "אין", "מטלטלין", "בו", "אלא", "בד'", "אמות"]) ∧
    (¬ withinLimit a d false ↔ 2 < a ∧ 4 < d) := by
  refine ⟨by decide, ?_⟩
  simp [withinLimit]

theorem consequence (k : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 26).take 5 = ["אין", "מטלטלין", "מרשות", "היחיד", "לכרמלית"]) ∧
    (withinLimit 3 4 false ∧ (crossingBar true k = true ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TwoRabbinicLimitsOnCarrying
