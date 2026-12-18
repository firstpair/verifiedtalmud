import VerifiedTalmud.Catalog
/-! 54a:2. The aligned passage compares the name of this restraint with the land given by Solomon to Hiram. Distinguish applying the restraint from its effectiveness in preventing mating. The aligned translation identifies Hiram’s complaint to Solomon. Assume effective restraint in the first case and test the suggested reading of the land name as unproductive. Other explanations follow. -/
namespace Talmud.TheBoundTailAndTheLandOfKavul
open Catalog

def words : List String := ["הרחלים", "יוצאות", "כבולות:", "מאי", "כבולות", "שמכבלין", "אליה", "שלהן", "למטה", "כדי", "שלא", "יעלו", "עליהן", "הזכרים", "מאי", "משמע", "דהאי", "כבול", "לישנא", "דלא", "עביד", "פירי", "הוא", "דכתיב", "(מלכים", "א", "ט,", "יג)", "מה", "הערים", "[האלה]", "אשר", "נתת", "לי", "אחי", "ויקרא", "(להן)", "ארץ", "כבול", "עד", "היום", "הזה"]

abbrev prevented1543 (bound effective : Bool) := bound && effective
abbrev comparison1543 (bound effective barren : Bool) := prevented1543 bound effective && barren
def inPassage (p : Person) : Bool := [«king-solomon»,«hiram»].contains p

theorem textualCase (b e : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «hiram» = true ∧
     (words.drop 5).take 9 = ["שמכבלין", "אליה", "שלהן", "למטה", "כדי", "שלא", "יעלו", "עליהן", "הזכרים"]) ∧
    (prevented1543 b e = true ↔ b = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem consequence (u : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «hiram» = true ∧
     (words.drop 17).take 6 = ["כבול", "לישנא", "דלא", "עביד", "פירי", "הוא"] ∧
     (words.drop 28).take 7 = ["מה", "הערים", "[האלה]", "אשר", "נתת", "לי", "אחי"] ∧
     (words.drop 37).take 2 = ["ארץ", "כבול"]) ∧
    (comparison1543 true true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TheBoundTailAndTheLandOfKavul
