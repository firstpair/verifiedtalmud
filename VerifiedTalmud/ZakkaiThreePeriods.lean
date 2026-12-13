import VerifiedTalmud.Catalog
/-! 41a:24. The three forty-year spans in the baraita. -/
namespace Talmud.ZakkaiThreePeriods
open Catalog

def words : List String := ["מאן", "בן", "זכאי", "אילימא", "רבי", "יוחנן", "בן", "זכאי", "מי", "הוה", "בסנהדרי", "והתניא", "כל", "שנותיו", "של", "רבי", "יוחנן", "בן", "זכאי", "מאה", "ועשרים", "שנה", "ארבעים", "שנה", "עסק", "בפרקמטיא", "מ'", "שנה", "למד", "ארבעים", "שנה", "לימד"]

def duration (s : String) : Nat := if s = "ארבעים" ∨ s = "מ'" then 40 else 0
def spans (p : Person) := if p = «rabban-yochanan-b-zakkai» then [22,26,29].map (fun i => duration words[i]!) else []
theorem three : spans «rabban-yochanan-b-zakkai» = [40,40,40] ∧ (spans «rabban-yochanan-b-zakkai»).sum = 120 ∧
    (words.drop 19).take 3 = ["מאה","ועשרים","שנה"] := by decide
theorem stages : ((spans «rabban-yochanan-b-zakkai»).take 2).sum = 80 ∧
    [words[25]!,words[28]!,words[31]!] = ["בפרקמטיא","למד","לימד"] := by decide
theorem middle (n : Nat) (h : 40+n+40 = (spans «rabban-yochanan-b-zakkai»).sum) : n = 40 := by
  rw [three.2.1] at h
  omega

end Talmud.ZakkaiThreePeriods
