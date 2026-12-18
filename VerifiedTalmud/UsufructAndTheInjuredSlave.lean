import VerifiedTalmud.Catalog
/-! 90a:3. No ordinance of Usha. Whether usufruct is like ownership. -/
namespace Talmud.UsufructAndTheInjuredSlave
open Catalog

def words : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "לית", "להו", "להני", "תנאי", "תקנת", "אושא", "והכא", "בקנין", "פירות", "כקנין", "הגוף", "דמי", "קמיפלגי"]

abbrev husbandOwns2988 (usufructIsOwnership : Bool) : Bool := usufructIsOwnership

theorem textualCase  :
    ((words.drop 0).take 10 = ["ואיבעית", "אימא", "דכולי", "עלמא", "לית", "להו", "להני", "תנאי", "תקנת", "אושא"]) ∧
    (husbandOwns2988 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["והכא", "בקנין", "פירות", "כקנין", "הגוף", "דמי", "קמיפלגי"]) ∧
    (husbandOwns2988 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UsufructAndTheInjuredSlave
