import VerifiedTalmud.Catalog
/-! 78a:7–9. The flags mark a usable flat top, the possibility of hanging an item on the stake, and Rav Ashi’s view that hanging counts. Abaye and Rava, named only in the English, do not count hanging. Hanging an item on the stake counts as use, whatever the state of the top. Rav Aḥa son of Rava then asks about a pillar filled with stakes. -/
namespace Talmud.StakesOnThePillar
open Catalog

def paragraph7 : List String := ["מאי", "טעמא", "לא", "משתמש", "ליה"]
def paragraph8 : List String := ["רב", "אשי", "אמר", "אפילו", "שגבוה", "שלשה", "מאי", "טעמא", "אפשר", "דתלי'", "ביה", "מידי"]
def paragraph9 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "מלאו", "כולו", "ביתדות", "מהו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev stillUsable (flatTop canHang ashiView : Bool) := flatTop || (ashiView && canHang)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 5).take 4 = ["רב", "אשי", "אמר", "אפילו"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 19).take 5 = ["רב", "אחא", "בריה", "דרבא", "לרב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 0).take 5 = ["מאי", "טעמא", "לא", "משתמש", "ליה"]) ∧
    (stillUsable false h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 13).take 4 = ["אפשר", "דתלי'", "ביה", "מידי"]) ∧
    (stillUsable f true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.StakesOnThePillar
