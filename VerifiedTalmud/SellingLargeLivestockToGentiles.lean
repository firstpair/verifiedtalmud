import VerifiedTalmud.Catalog
/-! 53a:11. The first flag marks a damaged animal, the second follows Rabbi Yehuda. Ben Beteira, who permits a horse, is not linked: he cannot be told apart in the catalog. A damaged animal. -/
namespace Talmud.SellingLargeLivestockToGentiles
open Catalog

def words : List String := ["מתני׳", "מקום", "שנהגו", "למכור", "בהמה", "דקה", "לנכרים", "מוכרין", "מקום", "שלא", "נהגו", "למכור", "אין", "מוכרין", "ובכל", "מקום", "אין", "מוכרין", "להם", "בהמה", "גסה", "עגלים", "וסייחין", "שלמין", "ושבורין", "ר'", "יהודה", "מתיר", "בשבורה", "בן", "בתירא", "מתיר", "בסוס"]

abbrev maySellLarge (damaged yehudaView : Bool) := damaged && yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 3 = ["יהודה", "מתיר", "בשבורה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 7 = ["ובכל", "מקום", "אין", "מוכרין", "להם", "בהמה", "גסה"]) ∧
    (maySellLarge d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 3 = ["יהודה", "מתיר", "בשבורה"]) ∧
    (maySellLarge true true = true ∧ maySellLarge false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellingLargeLivestockToGentiles
