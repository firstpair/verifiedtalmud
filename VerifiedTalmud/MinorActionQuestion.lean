import VerifiedTalmud.Catalog
/-! 13a:8–9. A true flag marks an action and a false flag a thought. Rabbi Ami objects that the mishnah already answers the question about action just as it answers the one about thought. -/
namespace Talmud.MinorActionQuestion
open Catalog

def paragraph8 : List String := ["רב", "נחמן", "בר", "יצחק", "מתני", "הכי", "א\"ר", "חייא", "בר", "אבא", "בעי", "רבי", "יוחנן", "קטן", "יש", "לו", "מעשה", "או", "אין", "לו", "מעשה"]
def paragraph9 : List String := ["אמר", "ליה", "רבי", "אמי", "ותיבעי", "ליה", "מחשבה", "מאי", "שנא", "מחשבה", "דלא", "קא", "מיבעיא", "ליה", "דתנן", "אין", "להן", "מחשבה", "מעשה", "נמי", "לא", "תיבעי", "ליה", "דתנן", "יש", "להן", "מעשה"]

def words : List String := paragraph8 ++ paragraph9
abbrev mishnahGrants (isAction : Bool) := isAction

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 7).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  if p = «rabbi-ammi» then decide ((words.drop 24).take 1 = ["אמי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 36).take 3 = ["אין", "להן", "מחשבה"] ∧
     (words.drop 45).take 3 = ["יש", "להן", "מעשה"]) ∧
    (mishnahGrants a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 13).take 8 = ["קטן", "יש", "לו", "מעשה", "או", "אין", "לו", "מעשה"]) ∧
    (mishnahGrants true = true ∧ mishnahGrants false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorActionQuestion
