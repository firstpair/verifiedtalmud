import VerifiedTalmud.Catalog
/-! 2b:10–12. Use whole cubits of requested height. The common four-cubit boundary is included in the compulsory portion. One reading requires prior construction. The other explains mention of collapse by the upper limit and also covers first construction. -/
namespace Talmud.RebuildingTheCourtyardWall
open Catalog

def paragraph10 : List String := ["והא", "וכן", "קתני", "אגויל", "וגזית"]
def paragraph11 : List String := ["ת\"ש", "כותל", "חצר", "שנפל", "מחייבין", "אותו", "לבנות", "עד", "ד'", "אמות", "נפל", "שאני"]
def paragraph12 : List String := ["ודקארי", "לה", "מאי", "קארי", "לה", "סיפא", "איצטריכא", "ליה", "מד'", "אמות", "ולמעלה", "אין", "מחייבין", "אותו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev compelled (general fell : Bool) (height : Nat) := (general = true ∨ fell = true) ∧ height ≤ 4

theorem textualCase (h : Nat) :
    ((words.drop 6).take 9 = ["כותל", "חצר", "שנפל", "מחייבין", "אותו", "לבנות", "עד", "ד'", "אמות"] ∧
     (words.drop 25).take 6 = ["מד'", "אמות", "ולמעלה", "אין", "מחייבין", "אותו"]) ∧
    ((compelled false true h ∧ ¬ compelled false true (h+1)) ↔ h = 4) := by
  refine ⟨by decide, ?_⟩
  simp [compelled] <;> omega

theorem consequence (f : Bool) (h : Nat) :
    ((words.drop 15).take 2 = ["נפל", "שאני"] ∧
     (words.drop 22).take 3 = ["סיפא", "איצטריכא", "ליה"]) ∧
    ((compelled true f h ∧ ¬ compelled false f h) ↔ f = false ∧ h ≤ 4) := by
  refine ⟨by decide, ?_⟩
  cases f <;> simp [compelled]

end Talmud.RebuildingTheCourtyardWall
