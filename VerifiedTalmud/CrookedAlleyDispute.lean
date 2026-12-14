import VerifiedTalmud.Catalog
/-! 6a:5–6. A true flag takes Rav’s view that it is treated as open at both ends. Shmuel treats it as closed. Measure the width in cubits. The discussion tests the case of more than ten. -/
namespace Talmud.CrookedAlleyDispute
open Catalog

def paragraph5 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "כוותיה", "דרב", "הונא", "מסתברא", "דאיתמר", "מבוי", "עקום", "רב", "אמר", "תורתו", "כמפולש", "ושמואל", "אמר", "תורתו", "כסתום"]
def paragraph6 : List String := ["במאי", "עסקינן", "אילימא", "ביותר", "מעשר", "בהא", "לימא", "שמואל", "תורתו", "כסתום"]

def words : List String := paragraph5 ++ paragraph6
abbrev treatedOpen (ravView : Bool) := ravView

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["דרב", "הונא"]) else
  if p = «rav» then decide ((words.drop 12).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["ושמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 10 = ["מבוי", "עקום", "רב", "אמר", "תורתו", "כמפולש", "ושמואל", "אמר", "תורתו", "כסתום"]) ∧
    (treatedOpen a ≠ treatedOpen b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (w : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 3 = ["אילימא", "ביותר", "מעשר"]) ∧
    (10 < w → ¬ (w ≤ 10)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CrookedAlleyDispute
