import VerifiedTalmud.Catalog
/-! 32a:7. For terumah outside the Land this argument requires both the specified bodily source of impurity and eating. The difference between eating and touching matters only with that source. Moving from contact alone to the restricted case requires eating. Merely changing the cause of impurity cannot change the outcome of the contact test. -/
namespace Talmud.ShmuelOnTerumahOutsideTheLand
open Catalog

def words : List String := ["בשלמא", "דר'", "יוסי", "ודרבי", "משום", "תרומת", "א\"י", "אלא", "דרב", "יוסף", "למה", "לי", "והא", "אמר", "שמואל", "אין", "תרומת", "חו\"ל", "אסורה", "אלא", "במי", "שטומאה", "יוצאה", "מגופו", "והני", "מילי", "באכילה", "אבל", "בנגיעה", "לא"]

def restricted (bodily eating : Bool) := bodily && eating

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 9 = ["אין", "תרומת", "חו\"ל", "אסורה", "אלא", "במי", "שטומאה", "יוצאה", "מגופו"] ∧
     (words.drop 24).take 6 = ["והני", "מילי", "באכילה", "אבל", "בנגיעה", "לא"]) ∧
    (restricted b true ≠ restricted b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 5 = ["אלא", "דרב", "יוסף", "למה", "לי"] ∧
     (words.drop 24).take 6 = ["והני", "מילי", "באכילה", "אבל", "בנגיעה", "לא"]) ∧
    (restricted b false = restricted (!b) false ∧ (restricted b e = true → e = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.ShmuelOnTerumahOutsideTheLand
