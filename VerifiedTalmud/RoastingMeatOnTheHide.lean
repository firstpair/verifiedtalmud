import VerifiedTalmud.Catalog
/-! 11a:16. The school parameter ranges over Beit Shammai and Beit Hillel. Consider salting meat on the hide. Contrast preparation for roasting with preparation for the pot in this statement. -/
namespace Talmud.RoastingMeatOnTheHide
open Catalog

def words : List String := ["בית", "שמאי", "אומרים", "אין", "נותנין", "את", "העור:", "תנא", "ושוין", "שמולחין", "עליו", "בשר", "לצלי", "אמר", "אביי", "לא", "שנו", "אלא", "לצלי", "אבל", "לקדרה", "לא"]

abbrev maySalt (shammai roast : Bool) := if shammai then roast else roast

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 5 = ["ושוין", "שמולחין", "עליו", "בשר", "לצלי"]) ∧
    (maySalt s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 7 = ["לא", "שנו", "אלא", "לצלי", "אבל", "לקדרה", "לא"]) ∧
    (maySalt s r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.RoastingMeatOnTheHide
