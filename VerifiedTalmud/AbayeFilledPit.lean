import VerifiedTalmud.Catalog
/-! 100a:4. Model the minimum dimensions in handbreadths. False means water and true means fruit. Other transfer conditions are fixed. Only a water-filled pit of adequate width can cross the modeled boundary by gaining depth. -/
namespace Talmud.AbayeFilledPit
open Catalog

def words : List String := ["ואמר", "אביי", "בור", "ברה\"ר", "עמוקה", "עשרה", "ורחבה", "ארבעה", "מלאה", "מים", "וזרק", "לתוכה", "חייב", "מלאה", "פירות", "וזרק", "לתוכה", "פטור", "מ\"ט", "מים", "לא", "מבטלי", "מחיצתא", "פירות", "מבטלי", "מחיצתא", "תניא", "נמי", "הכי", "הזורק", "מן", "הים", "לאיסרטיא", "ומן", "האיסרטיא", "לים", "פטור", "ר\"ש", "אומר", "אם", "יש", "במקום", "שזרק", "עמוק", "עשרה", "ורחב", "ארבעה", "חייב:"]

abbrev effective (depth width : Nat) (fruit : Bool) := 10 ≤ depth ∧ 4 ≤ width ∧ fruit = false

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (d w : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 4 = ["עמוקה", "עשרה", "ורחבה", "ארבעה"] ∧
     (words.drop 19).take 7 = ["מים", "לא", "מבטלי", "מחיצתא", "פירות", "מבטלי", "מחיצתא"]) ∧
    ((effective d w false ∧ ¬ effective d w true) ↔ 10 ≤ d ∧ 4 ≤ w) := by
  refine ⟨by decide, ?_⟩
  simp [effective]

theorem consequence (d w : Nat) (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 5 = ["מלאה", "מים", "וזרק", "לתוכה", "חייב"] ∧
     (words.drop 13).take 5 = ["מלאה", "פירות", "וזרק", "לתוכה", "פטור"]) ∧
    ((¬ effective d w f ∧ effective (d+1) w f) ↔ d = 9 ∧ 4 ≤ w ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> simp [effective] <;> omega

end Talmud.AbayeFilledPit
