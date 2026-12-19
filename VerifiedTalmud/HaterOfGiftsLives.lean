import VerifiedTalmud.Catalog
/-! 28a:12–13. He never took gifts. Who hates gifts will live. -/
namespace Talmud.HaterOfGiftsLives
open Catalog

def paragraph12 : List String := ["א\"ל", "מימי", "לא", "קבלתי", "מתנות", "ולא", "עמדתי", "על", "מדותי", "וותרן", "בממוני", "הייתי"]
def paragraph13 : List String := ["לא", "קבלתי", "מתנות", "כי", "הא", "דר'", "אלעזר", "כי", "הוו", "משדרי", "ליה", "מתנות", "מבי", "נשיאה", "לא", "הוה", "שקיל", "כי", "הוה", "מזמני", "ליה", "לא", "הוה", "אזיל", "אמר", "להו", "לא", "ניחא", "לכו", "דאחיה", "דכתיב", "(משלי", "טו,", "כז)", "שונא", "מתנות", "יחיה", "ר'", "זירא", "כי", "הוו", "משדרי", "ליה", "מבי", "נשיאה", "לא", "הוה", "שקיל", "כי", "הוה", "מזמני", "ליה", "אזיל", "אמר", "אתייקורי", "דמתייקרי", "בי"]

def words : List String := paragraph12 ++ paragraph13
abbrev accepts3573 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 49).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 1).take 4 = ["מימי", "לא", "קבלתי", "מתנות"]) ∧
    (accepts3573 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 46).take 3 = ["שונא", "מתנות", "יחיה"]) ∧
    (accepts3573 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaterOfGiftsLives
