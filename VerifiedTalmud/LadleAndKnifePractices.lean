import VerifiedTalmud.Catalog
/-! 142b:16. Code the ladle placed on sheaves as one and the knife placed on a young dove as two. Zero means no practice is reported. Rav Yosef objects that the leniency was stated for one who forgot, not for doing so at the outset. -/
namespace Talmud.LadleAndKnifePractices
open Catalog

def words : List String := ["אביי", "מנח", "כפא", "אכיפי", "רבא", "מנח", "סכינא", "אבר", "יונה", "ומטלטלה", "אמר", "רב", "יוסף", "כמה", "חריפא", "שמעתתא", "דדרדקי", "אימר", "דאמור", "רבנן", "בשוכח", "לכתחילה", "מי", "אמור"]

abbrev placed (p : Person) : Nat := if p = «abaye» then 1 else if p = «rava» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 1 = ["יוסף"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 10 = ["אביי", "מנח", "כפא", "אכיפי", "רבא", "מנח", "סכינא", "אבר", "יונה", "ומטלטלה"]) ∧
    (placed «abaye» = 1 ∧ placed «rava» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 17).take 7 = ["אימר", "דאמור", "רבנן", "בשוכח", "לכתחילה", "מי", "אמור"]) ∧
    (placed «rav-yosef-b-chiyya» = 0 ∧ placed «abaye» ≠ placed «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LadleAndKnifePractices
