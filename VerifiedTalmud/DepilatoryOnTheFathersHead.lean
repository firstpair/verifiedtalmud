import VerifiedTalmud.Catalog
/-! 86a:5–6. The first flag marks a depilatory smeared on the head, the second hair that grows back; with the depilatory it does not. Pain, healing, loss of time, humiliation and the permanent damage each count once. -/
namespace Talmud.DepilatoryOnTheFathersHead
open Catalog

def paragraph5 : List String := ["אמרי", "הכא", "במאי", "עסקינן", "כגון", "שסכו", "נשא", "דלא", "הדר"]
def paragraph6 : List String := ["צער", "דאית", "ליה", "קרטופני", "ברישיה", "וצווחי", "מהנהו", "קרטופני", "ריפוי", "דבעיא", "אסויי", "שבת", "דהוה", "מרקיד", "בי", "כובי", "דבעיא", "מחוי", "גוני", "ארישא", "ולא", "מחוי", "מהנהו", "קרטופני", "בושת", "אין", "לך", "בושת", "גדול", "מזה"]

def words : List String := paragraph5 ++ paragraph6
abbrev payAll (smeared hairReturns : Bool) := smeared && !hairReturns
abbrev indemnityCount (pain healing idleness shame damage : Nat) : Nat := pain + healing + idleness + shame + damage

theorem textualCase (r : Bool) :
    ((words.drop 4).take 5 = ["כגון", "שסכו", "נשא", "דלא", "הדר"]) ∧
    (payAll true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Nat) :
    ((words.drop 9).take 5 = ["צער", "דאית", "ליה", "קרטופני", "ברישיה"]) ∧
    (p = 1 → indemnityCount p 1 1 1 1 = 5) := by
  refine ⟨by decide, ?_⟩
  unfold indemnityCount
  omega

end Talmud.DepilatoryOnTheFathersHead
