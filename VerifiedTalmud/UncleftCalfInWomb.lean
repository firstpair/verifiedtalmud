import VerifiedTalmud.Catalog
/-! 68b:9. The flag records that it emerged into the air of the world. The passage limits Rabbi Shimon’s prohibition to one that was born. -/
namespace Talmud.UncleftCalfInWomb
open Catalog

def words : List String := ["ואליבא", "דרבי", "שמעון", "דאמר", "רבי", "שמעון", "קלוט", "בן", "פרה", "אסור", "ה\"מ", "היכא", "דיצא", "לאויר", "העולם", "אבל", "במעי", "אמו", "שרי"]

abbrev forbidden (born : Bool) := born

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["שמעון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["קלוט", "בן", "פרה", "אסור"]) ∧
    (forbidden b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 4 = ["אבל", "במעי", "אמו", "שרי"]) ∧
    (forbidden false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.UncleftCalfInWomb
