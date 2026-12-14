import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81b:4. The flag marks the Sabbath. Rav Natan bar Oshaya explains that the statement adds the Sabbath to the weekday prohibition. One might have allowed it on the Sabbath because the shard then has the status of a utensil. The statement rejects this. -/
namespace Talmud.WipingWithShardOnShabbat
open Catalog

def words : List String := ["א\"ר", "יוחנן", "אסור", "לקנח", "בחרס", "בשבת", "מאי", "טעמא", "אילימא", "משום", "סכנה", "אפילו", "בחול", "נמי", "ואלא", "משום", "כשפים", "אפי'", "בחול", "נמי", "לא", "ואלא", "משום", "השרת", "נימין", "דבר", "שאין", "מתכוין", "הוא", "אמר", "להו", "רב", "נתן", "בר", "אושעיא", "גברא", "רבה", "אמר", "מילתא", "נימא", "בה", "טעמא", "לא", "מיבעיא", "בחול", "דאסור", "אבל", "בשבת", "הואיל", "ואיכא", "תורת", "כלי", "עליו", "שפיר", "דמי", "קמ\"ל"]

abbrev assumed (shabbat : Bool) := !shabbat
abbrev taught (shabbat : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["יוחנן", "אסור", "לקנח"]) else
  if p = «rav-natan-b-oshaya» then decide ((words.drop 32).take 3 = ["נתן", "בר", "אושעיא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 2).take 4 = ["אסור", "לקנח", "בחרס", "בשבת"]) ∧
    (taught s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 48).take 7 = ["הואיל", "ואיכא", "תורת", "כלי", "עליו", "שפיר", "דמי"]) ∧
    ((assumed s = false ↔ s = true) ∧ taught s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WipingWithShardOnShabbat
