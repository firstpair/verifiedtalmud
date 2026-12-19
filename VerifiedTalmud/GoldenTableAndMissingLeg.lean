import VerifiedTalmud.Catalog
/-! 25a:3. Read the gift to Rabbi Ḥanina ben Dosa and his wife as an advance of one leg against the table in the dream. The narrative begins on 24b. In the narrative accounting model the observed two legs uniquely determine the one-leg gift. -/
namespace Talmud.GoldenTableAndMissingLeg
open Catalog

def words : List String := ["אמרה", "ליה", "דביתהו", "עד", "אימת", "ניזיל", "ונצטער", "כולי", "האי", "אמר", "לה", "מאי", "נעביד", "בעי", "רחמי", "דניתבו", "לך", "מידי", "בעא", "רחמי", "יצתה", "כמין", "פיסת", "יד", "ויהבו", "ליה", "חד", "כרעא", "דפתורא", "דדהבא", "(חזאי)", "בחלמא", "עתידי", "צדיקי", "דאכלי", "אפתורא", "דדהבא", "דאית", "ליה", "תלת", "כרעי", "(ואת)", "אוכלת", "אפתורא", "דתרי", "כרעי"]

def context24bp12 : List String := ["אמר", "רב", "יוסף", "מאי", "אהניא", "ליה", "צלותא", "דכהן", "גדול", "לגבי", "רבי", "חנינא", "בן", "דוסא", "דתנן", "היה", "מתפלל", "תפלה", "קצרה", "בבית", "החיצון", "מאי", "מצלי", "רבין", "בר", "אדא", "ורבא", "בר", "אדא", "דאמרי", "תרוייהו", "משמיה", "דרב", "יהודה", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתהא", "השנה", "הזו", "גשומה", "ושחונה", "שחונה", "מעלייתא", "היא", "אדרבה", "גריעותא", "היא"]
def context24bp14 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "בכל", "יום", "ויום", "בת", "קול", "יוצאת", "ואומרת", "כל", "העולם", "כולו", "ניזון", "בשביל", "חנינא", "בני", "וחנינא", "בני", "דיו", "בקב", "חרובים", "מע\"ש", "לע\"ש", "הוה", "רגילא", "דביתהו", "למיחמא", "תנורא", "כל", "מעלי", "דשבתא", "ושדייא", "אקטרתא"]
def legsInVision (givenNow : Nat) := 3 - givenNow
def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-dosa» then decide ((context24bp12.drop 10).take 4 = ["רבי", "חנינא", "בן", "דוסא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 0).take 3 = ["אמרה", "ליה", "דביתהו"] ∧
     (words.drop 24).take 6 = ["ויהבו", "ליה", "חד", "כרעא", "דפתורא", "דדהבא"]) ∧
    (((context24bp14.drop 21).take 3 = ["דיו", "בקב", "חרובים"]) ∧ (legsInVision 1 = 2 ∧ legsInVision 0 = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 37).take 4 = ["דאית", "ליה", "תלת", "כרעי"] ∧
     (words.drop 43).take 3 = ["אפתורא", "דתרי", "כרעי"]) ∧
    (((context24bp14.drop 21).take 3 = ["דיו", "בקב", "חרובים"]) ∧ (legsInVision n = 2 ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold legsInVision
  omega

end Talmud.GoldenTableAndMissingLeg
