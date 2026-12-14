import VerifiedTalmud.Catalog
/-! 100b:14. Classify exclusions only. Escaping these two exclusions need not itself create a duty to swear. Compare the two categories with precisely one flag set. Rabbi Meir’s seller oath supplies the contrast. -/
namespace Talmud.SellerOathContrast
open Catalog

def words : List String := ["זה", "אומר", "ברשותי", "וזה", "אומר", "ברשותי", "ישבע", "המוכר", "שברשותו", "ילדה", "לפי", "שכל", "הנשבעין", "שבתורה", "נשבעין", "ולא", "משלמין", "דברי", "ר\"מ", "וחכ\"א", "אין", "נשבעין", "לא", "על", "העבדים", "ולא", "על", "הקרקעות"]

abbrev excluded (slave land : Bool) := slave || land

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 8 = ["אין", "נשבעין", "לא", "על", "העבדים", "ולא", "על", "הקרקעות"]) ∧
    (excluded s l = false ↔ s = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 4 = ["ישבע", "המוכר", "שברשותו", "ילדה"]) ∧
    (excluded a (!a) = true ∧ excluded (!a) a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SellerOathContrast
