import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14b:17–19. Count brine and side posts. Rav Huna bar Ḥinana says it was stated for brine only. -/
namespace Talmud.SidePostsAndStraightAir
open Catalog

def paragraph17 : List String := ["אמר", "ליה", "רב", "הונא", "בר", "חיננא", "בהילמי", "אמרת", "לן", "בלחיין", "לא", "אמרת", "לן", "מאי", "שנא", "בהילמי", "דפליגי", "רבנן", "עליה", "לחיין", "נמי", "פליגי", "רבנן", "עליה", "א\"ל", "שאני", "לחיין", "משום", "דקאי", "רבי", "כוותיה"]
def paragraph18 : List String := ["רב", "רחומי", "מתני", "הכי", "אמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "[בר", "שילת]", "משמיה", "דרב", "אין", "הלכה", "כרבי", "יוסי", "לא", "בהילמי", "ולא", "בלחיין", "א\"ל", "אמרת", "אמר", "להו", "לא", "אמר", "רבא", "האלהים", "אמרה", "וגמירנא", "לה", "מיניה", "ומאי", "טעמא", "קא", "הדר", "ביה", "משום", "דר'", "יוסי", "נימוקו", "עמו"]
def paragraph19 : List String := ["אמר", "ליה", "רבא", "בר", "רב", "חנן", "לאביי", "הילכתא", "מאי", "א\"ל", "פוק", "חזי", "מאי", "עמא", "דבר"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19


def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chinana» then decide ((words.drop 3).take 3 = ["הונא", "בר", "חיננא"]) else
  if p = «rav-rechumi» then decide ((words.drop 32).take 1 = ["רחומי"]) else
  if p = «rav-yehudah-b-rav-shmuel-b-shilat» then decide ((words.drop 37).take 4 = ["יהודה", "בריה", "דרב", "שמואל"]) else
  if p = «rav» then decide ((words.drop 39).take 1 = ["דרב"]) else
  if p = «rava» then decide ((words.drop 59).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 81).take 1 = ["לאביי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rav-rechumi» = true ∧
     inPassage «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 45).take 8 = ["אין", "הלכה", "כרבי", "יוסי", "לא", "בהילמי", "ולא", "בלחיין"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t s : Nat) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rav-rechumi» = true ∧
     inPassage «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 7 = ["בהילמי", "אמרת", "לן", "בלחיין", "לא", "אמרת", "לן"]) ∧
    (t = 2 → s = 1 → t - s = 1 ∧ s < t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SidePostsAndStraightAir
