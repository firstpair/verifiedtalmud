import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 117b:11. Rav Aha bar Adda reports Ulla’s series at 117b:7. For the upper story at 117b:10–11 test window count and height independently, allowing an unchanged feature. Neither adding windows nor reducing height licenses its reverse. This comparison assumes no tradeoff between the features. -/
namespace Talmud.WindowsAndHeightInTheUpperStory
open Catalog

def words : List String := ["בכפיסין", "אין", "שומעין", "לו", "בלבנים", "שומעין", "לו", "בארזים", "אין", "שומעין", "לו", "בשקמה", "שומעין", "לו", "לרבות", "בחלונות", "שומעין", "לו", "למעט", "בחלונות", "אין", "שומעין", "לו", "להגביה", "אין", "שומעין", "לו", "למעט", "שומעין", "לו"]

def context117bp7 : List String := ["אמר", "רב", "אחא", "בר", "אדא", "משמיה", "דעולא", "תחתון", "הבא", "לשנות", "בגויל", "שומעין", "לו", "בגזית", "אין", "שומעין", "לו"]
abbrev allowed2041 (oldWindows newWindows oldHeight newHeight : Nat) := oldWindows ≤ newWindows ∧ newHeight ≤ oldHeight
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-adda» then decide ((context117bp7.drop 1).take 4 = ["רב", "אחא", "בר", "אדא"]) else
  if p = «ulla» then decide ((context117bp7.drop 6).take 1 = ["דעולא"]) else
  false

theorem textualCase (a b c x y z : Nat) :
    (inPassage «rav-aha-b-adda» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 14).take 9 = ["לרבות", "בחלונות", "שומעין", "לו", "למעט", "בחלונות", "אין", "שומעין", "לו"]) ∧
    (allowed2041 a b x y → allowed2041 b c y z → allowed2041 a c x z) := by
  refine ⟨by decide, ?_⟩
  unfold allowed2041
  omega

theorem consequence (a b x y : Nat) :
    (inPassage «rav-aha-b-adda» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 23).take 7 = ["להגביה", "אין", "שומעין", "לו", "למעט", "שומעין", "לו"]) ∧
    ((allowed2041 a b x y ∧ allowed2041 b a y x) ↔ a = b ∧ x = y) := by
  refine ⟨by decide, ?_⟩
  unfold allowed2041
  omega

end Talmud.WindowsAndHeightInTheUpperStory
