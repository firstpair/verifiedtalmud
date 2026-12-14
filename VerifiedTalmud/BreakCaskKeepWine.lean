import VerifiedTalmud.Catalog
/-! 16a:7. The flags record breaking the cask and preserving its wine. The parable compares the command to strike Job while preserving his life. Either omission is a failure. -/
namespace Talmud.BreakCaskKeepWine
open Catalog

def words : List String := ["(איוב", "ב,", "ד)", "ויען", "השטן", "את", "ה'", "ויאמר", "עור", "בעד", "עור", "וכל", "אשר", "לאיש", "יתן", "בעד", "נפשו", "אולם", "שלח", "נא", "ידך", "וגע", "אל", "עצמו", "ואל", "בשרו", "אם", "לא", "(על)", "פניך", "יברכך", "ויאמר", "ה'", "אל", "השטן", "הנו", "בידך", "אך", "את", "נפשו", "שמור", "ויצא", "השטן", "מאת", "פני", "ה'", "ויך", "את", "איוב", "וגו'", "אמר", "רבי", "יצחק", "קשה", "צערו", "של", "שטן", "יותר", "משל", "איוב", "משל", "לעבד", "שאמר", "לו", "רבו", "שבור", "חבית", "ושמור", "את", "יינה"]

abbrev obeyed (broke kept : Bool) := broke && kept

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 52).take 1 = ["יצחק"]) else
  if p = «job-of-uz» then decide ((words.drop 48).take 1 = ["איוב"]) else
  false

theorem textualCase (b k : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 65).take 5 = ["שבור", "חבית", "ושמור", "את", "יינה"]) ∧
    (obeyed b k = true ↔ b = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases k <;> decide

theorem consequence (b k : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 37).take 4 = ["אך", "את", "נפשו", "שמור"]) ∧
    (obeyed b k = false ↔ b = false ∨ k = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases k <;> decide

end Talmud.BreakCaskKeepWine
