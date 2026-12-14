import VerifiedTalmud.Catalog
/-! 3b:16–18. Twenty-four against sixteen cubits for the clearing; sixteen against twelve for the perimeter. The work area is taken as four cubits beside the vines, as the standard commentary explains: eight cubits in all for a clearing bordered by vines on both sides, four for a perimeter bordered on one side. Below the minimum nothing is sown. -/
namespace Talmud.VineyardClearingAndPerimeter
open Catalog

def paragraph16 : List String := ["דתנן", "קרחת", "הכרם", "ב\"ש", "אומרים", "עשרים", "וארבע", "אמות", "וב\"ה", "אומרים", "שש", "עשרה", "אמות", "ומחול", "הכרם", "בית", "שמאי", "אומרים", "שש", "עשרה", "אמות", "ובית", "הלל", "אומרים", "שתים", "עשרה", "אמות"]
def paragraph17 : List String := ["איזו", "היא", "קרחת", "הכרם", "כרם", "שחרב", "אמצעיתו", "אין", "שם", "שש", "עשרה", "אמות", "לא", "יביא", "זרע", "לשם", "היו", "שם", "שש", "עשרה", "אמה", "נותן", "לו", "כדי", "עבודתו", "וזורע", "את", "המותר"]
def paragraph18 : List String := ["ואיזהו", "מחול", "הכרם", "בין", "כרם", "לגדר", "אין", "שם", "שתים", "עשרה", "אמה", "לא", "יביא", "זרע", "לשם", "היו", "שם", "שתים", "עשרה", "אמה", "נותן", "לו", "כדי", "עבודתו", "וזורע", "את", "השאר"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev sown (width minimum workArea : Nat) : Nat := if width ≥ minimum then width - workArea else 0

theorem textualCase (a b c d : Nat) :
    ((words.drop 4).take 4 = ["אומרים", "עשרים", "וארבע", "אמות"] ∧
     (words.drop 15).take 12 = ["בית", "שמאי", "אומרים", "שש", "עשרה", "אמות", "ובית", "הלל", "אומרים", "שתים", "עשרה", "אמות"]) ∧
    (a = 24 → b = 16 → c = 16 → d = 12 → a - b = 8 ∧ c - d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    ((words.drop 34).take 9 = ["אין", "שם", "שש", "עשרה", "אמות", "לא", "יביא", "זרע", "לשם"] ∧
     (words.drop 58).take 8 = ["בין", "כרם", "לגדר", "אין", "שם", "שתים", "עשרה", "אמה"]) ∧
    (sown 16 16 8 = 8 ∧ sown 15 16 8 = 0 ∧ sown 12 12 4 = 8 ∧ sown 11 12 4 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VineyardClearingAndPerimeter
