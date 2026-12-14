import VerifiedTalmud.Catalog
/-! 63a:19. The first flag marks scholars who are pleasant to each other, the second that they are engaged in halakha. “Speaking” means gentle speech; only then does the Lord hearken. -/
namespace Talmud.ScholarsAgreeableInHalakha
open Catalog

def words : List String := ["א\"ר", "ירמיה", "אמר", "ר'", "שמעון", "בן", "לקיש", "שני", "תלמידי", "חכמים", "הנוחין", "זה", "לזה", "בהלכה", "הקדוש", "ברוך", "הוא", "מקשיב", "להן", "שנאמר", "(מלאכי", "ג,", "טז)", "אז", "נדברו", "יראי", "ה'", "וגו'", "אין", "דיבור", "אלא", "נחת", "שנאמר", "(תהלים", "מז,", "ד)", "ידבר", "עמים", "תחתינו"]

abbrev heavenListens (agreeable inHalakha : Bool) : Bool := agreeable && inHalakha

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["ירמיה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 7 = ["שני", "תלמידי", "חכמים", "הנוחין", "זה", "לזה", "בהלכה"]) ∧
    (heavenListens true true = true ∧ heavenListens false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a h : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 28).take 4 = ["אין", "דיבור", "אלא", "נחת"]) ∧
    (heavenListens a h = true ↔ (a = true ∧ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

end Talmud.ScholarsAgreeableInHalakha
