import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20a:16–17. Compare the affirmative cases in the two reports, restricting the second to the case explicitly described in the message to Rabbi Ammi. Rabbi Yehuda Nesia sends the report to Rabbi Ami. His ordinal is left open. In the unseen case, the report in Yohanan’s name affirms pressure to sanctify, the very case excluded by the first account. -/
namespace Talmud.YohananNewMoonReports
open Catalog

def paragraph16 : List String := ["וכי", "הא", "דאמר", "רבי", "יהושע", "בן", "לוי", "מאיימין", "על", "העדים", "על", "החדש", "שנראה", "בזמנו", "לעברו", "ואין", "מאיימין", "על", "העדים", "על", "החדש", "שלא", "נראה", "בזמנו", "לקדשו"]
def paragraph17 : List String := ["איני", "והא", "שלח", "ליה", "רבי", "יהודה", "נשיאה", "לרבי", "אמי", "הוו", "יודעין", "שכל", "ימיו", "של", "רבי", "יוחנן", "היה", "מלמדנו", "מאיימין", "על", "העדים", "על", "החדש", "שלא", "נראה", "בזמנו", "לקדשו", "אע\"פ", "שלא", "ראוהו", "יאמרו", "ראינו"]

def words : List String := paragraph16 ++ paragraph17
abbrev leviReport (seen postpone : Bool) := seen && postpone
abbrev yohananReport (seen postpone : Bool) := !seen && !postpone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 1 = ["לוי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 33).take 1 = ["אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 1 = ["יוחנן"]) else
  if p = «yehudah-nesia-letter-ammi» then decide ((words.drop 29).take 3 = ["רבי", "יהודה", "נשיאה"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «yehudah-nesia-letter-ammi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["רבי", "יהושע", "בן", "לוי"] ∧
     (words.drop 12).take 3 = ["שנראה", "בזמנו", "לעברו"] ∧
     (words.drop 21).take 4 = ["שלא", "נראה", "בזמנו", "לקדשו"]) ∧
    ((leviReport s p || yohananReport s p) = true ↔ s = p) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 5 = ["שכל", "ימיו", "של", "רבי", "יוחנן"] ∧
     (words.drop 52).take 5 = ["אע\"פ", "שלא", "ראוהו", "יאמרו", "ראינו"]) ∧
    (yohananReport s p = true ↔ s = false ∧ p = false ∧ leviReport s p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.YohananNewMoonReports
