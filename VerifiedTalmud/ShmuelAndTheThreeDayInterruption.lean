import VerifiedTalmud.Catalog
/-! 60a:13. Using completed months and days, a further day first crosses the stated interruption threshold after two days, provided the twenty-four months have elapsed. Both transmissions retain the three-day threshold. Once reached at the specified age, a longer unbroken interval still meets it. -/
namespace Talmud.ShmuelAndTheThreeDayInterruption
open Catalog

def words : List String := ["פירש", "לאחר", "עשרים", "וארבעה", "חדש", "וחזר", "כיונק", "שקץ:", "וכמה", "אמר", "רב", "יהודה", "בר", "חביבא", "אמר", "שמואל", "שלשה", "ימים", "איכא", "דאמרי", "תני", "רב", "יהודה", "בר", "חביבא", "קמיה", "דשמואל", "שלשה", "ימים"]

def interrupted (months days : Nat) := months ≥ 24 ∧ days ≥ 3

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 1 = ["שמואל"]) else
  false

theorem textualCase (m d : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 4 = ["לאחר", "עשרים", "וארבעה", "חדש"] ∧
     (words.drop 14).take 4 = ["אמר", "שמואל", "שלשה", "ימים"]) ∧
    ((¬ interrupted m d ∧ interrupted m (d+1)) ↔ 24 ≤ m ∧ d = 2) := by
  refine ⟨by decide, ?_⟩
  unfold interrupted
  omega

theorem consequence (m d e n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 11 = ["איכא", "דאמרי", "תני", "רב", "יהודה", "בר", "חביבא", "קמיה", "דשמואל", "שלשה", "ימים"]) ∧
    (interrupted m d → d ≤ e → m ≤ n → interrupted n e) := by
  refine ⟨by decide, ?_⟩
  unfold interrupted
  omega

end Talmud.ShmuelAndTheThreeDayInterruption
