import VerifiedTalmud.Catalog
/-! 11a:21. Each flag says whether that sage holds the first reading. The wording assigns one reading to each without saying which. The paragraph alone does not settle who said which. -/
namespace Talmud.TiphsahGazaReadings
open Catalog

def words : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(מלכים", "א", "ה,", "ד)", "כי", "הוא", "רודה", "בכל", "עבר", "הנהר", "מתפסח", "ועד", "עזה", "רב", "ושמואל", "חד", "אמר", "תפסח", "בסוף", "העולם", "ועזה", "בסוף", "העולם", "וחד", "אמר", "תפסח", "ועזה", "בהדי", "הדדי", "הוו", "קיימי", "כשם", "שמלך", "על", "תפסח", "ועל", "עזה", "כך", "מלך", "על", "כל", "העולם", "כולו"]

abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 17).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 1 = ["ושמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 8 = ["חד", "אמר", "תפסח", "בסוף", "העולם", "ועזה", "בסוף", "העולם"] ∧
     (words.drop 27).take 8 = ["וחד", "אמר", "תפסח", "ועזה", "בהדי", "הדדי", "הוו", "קיימי"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 41).take 6 = ["כך", "מלך", "על", "כל", "העולם", "כולו"]) ∧
    (fits a b = fits b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TiphsahGazaReadings
