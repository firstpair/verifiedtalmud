import VerifiedTalmud.Catalog
/-! 28a:11. Yaakov the heretic put poison on Rabbi Abbahu’s leg. The flags mark the poison and its being licked off. Rabbi Ammi and Rabbi Assi licked the poison off; otherwise it would have been amputated. -/
namespace Talmud.RabbiAbbahuAndThePoisonedSalve
open Catalog

def words : List String := ["והא", "רבי", "אבהו", "דאדם", "חשוב", "הוה", "ורמא", "ליה", "יעקב", "מינאה", "סמא", "אשקיה", "ואי", "לא", "רבי", "אמי", "ורבי", "אסי", "דלחכוהו", "לשקיה", "פסקיה", "לשקיה"]

abbrev legSaved (poisoned licked : Bool) := !poisoned || licked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אבהו"]) else
  if p = «yaakov-the-heretic» then decide ((words.drop 8).take 2 = ["יעקב", "מינאה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 15).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 17).take 1 = ["אסי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «yaakov-the-heretic» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 6).take 5 = ["ורמא", "ליה", "יעקב", "מינאה", "סמא"]) ∧
    (legSaved true false = false ∧ legSaved false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «yaakov-the-heretic» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 14).take 6 = ["רבי", "אמי", "ורבי", "אסי", "דלחכוהו", "לשקיה"]) ∧
    (legSaved p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RabbiAbbahuAndThePoisonedSalve
