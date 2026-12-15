import VerifiedTalmud.Catalog
/-! 14b:9. Use the two size classes and set aside the subsequent exceptions. Model each permission separately by damage or status as a riding horse. Leave ben Beteira’s given name unspecified. -/
namespace Talmud.CustomAndTwoLivestockExceptions
open Catalog

def words : List String := ["מתני׳", "מקום", "שנהגו", "למכור", "בהמה", "דקה", "לעובדי", "כוכבים", "מוכרין", "מקום", "שנהגו", "שלא", "למכור", "אין", "מוכרין", "ובכל", "מקום", "אין", "מוכרין", "להם", "בהמה", "גסה", "עגלים", "וסייחים", "שלמין", "ושבורין", "ר'", "יהודה", "מתיר", "בשבורה", "ובן", "בתירא", "מתיר", "בסוס:"]

abbrev allowed (small custom exceptionApplies : Bool) := if small then custom else exceptionApplies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 5 = ["מקום", "שנהגו", "למכור", "בהמה", "דקה"] ∧
     (words.drop 15).take 7 = ["ובכל", "מקום", "אין", "מוכרין", "להם", "בהמה", "גסה"]) ∧
    (allowed s true false ≠ allowed s false false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c damaged horse : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 7 = ["יהודה", "מתיר", "בשבורה", "ובן", "בתירא", "מתיר", "בסוס:"]) ∧
    (allowed false c damaged ≠ allowed false c horse ↔ damaged ≠ horse) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases damaged <;> cases horse <;> decide

end Talmud.CustomAndTwoLivestockExceptions
