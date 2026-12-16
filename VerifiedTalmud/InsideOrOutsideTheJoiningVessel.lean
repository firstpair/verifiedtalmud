import VerifiedTalmud.Catalog
/-! 24a:15. One proposal limits joining to contact inside. The other disregards the distinction. The text leaves the choice open. Inside contact gives a common positive result. Outside contact would distinguish the hypotheses without settling them. -/
namespace Talmud.InsideOrOutsideTheJoiningVessel
open Catalog

def words : List String := ["כי", "תנן", "כלי", "מצרף", "ה\"מ", "דנגע", "מגואי", "אבל", "מבראי", "לא", "או", "דילמא", "לא", "שנא", "תיקו:"]

abbrev joins108 (restricted inside : Bool) := !restricted || inside

theorem textualCase (i : Bool) :
    ((words.drop 2).take 8 = ["כלי", "מצרף", "ה\"מ", "דנגע", "מגואי", "אבל", "מבראי", "לא"] ∧
     (words.drop 10).take 5 = ["או", "דילמא", "לא", "שנא", "תיקו:"]) ∧
    (joins108 true i ≠ joins108 false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 5).take 2 = ["דנגע", "מגואי"] ∧
     (words.drop 10).take 4 = ["או", "דילמא", "לא", "שנא"]) ∧
    (joins108 a false = joins108 b false ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.InsideOrOutsideTheJoiningVessel
