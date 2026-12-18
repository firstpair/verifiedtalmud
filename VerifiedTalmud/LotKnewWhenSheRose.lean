import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23a:18–19. It is taught in the name of Rabbi Yosei bar Rav Ḥoni: Lot did not know when she lay down but knew when she arose. The flags mark that he knew afterwards and that he drank again. While he did not know, he is not culpable. What happened happened; the difference is that on the next night he should not have drunk wine. Knowing, and drinking again, he is culpable. -/
namespace Talmud.LotKnewWhenSheRose
open Catalog

def paragraph18 : List String := ["והא", "מינס", "אניס", "תנא", "משום", "רבי", "יוסי", "בר", "רב", "חוני", "למה", "נקוד", "על", "וי\"ו", "(בראשית", "יט,", "לג)", "ובקומה", "של", "בכירה", "לומר", "שבשכבה", "לא", "ידע", "אבל", "בקומה", "ידע"]
def paragraph19 : List String := ["ומאי", "הוה", "ליה", "למיעבד", "מאי", "דהוה", "הוה", "נפקא", "מינה", "דלפניא", "אחרינא", "לא", "איבעי", "למישתי", "חמרא:"]

def words : List String := paragraph18 ++ paragraph19
abbrev culpable (knewAfterwards drankAgain : Bool) : Bool := knewAfterwards && drankAgain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yosei-b-rav-honi» then decide ((words.drop 5).take 5 = ["רבי", "יוסי", "בר", "רב", "חוני"]) else
  false

def attribution14 : List String := ["מי", "דמי", "אנן", "קאמרינן", "חדא", "דרך", "הכא", "שני", "דרכים", "אלא", "משל", "ללוט", "ושתי", "בנותיו", "עמו", "הן", "שנתכוונו", "לשם", "מצוה", "וצדיקים", "ילכו", "בם", "הוא", "שנתכוין", "לשם", "עבירה", "ופושעים", "יכשלו", "בם"]
def attribution16 : List String := ["(בראשית", "יג,", "י)", "וישא", "לוט", "(בראשית", "לט,", "ז)", "ותשא", "אשת", "אדוניו", "את", "עיניה", "[את", "עיניו]", "(שופטים", "יד,", "ג)", "כי", "היא", "ישרה", "בעיני"]

def participant (p : Person) : Bool :=
  if p = «daughters-of-lot» then decide ((attribution14.drop 12).take 2 = ["ושתי", "בנותיו"]) else
  if p = «lot» then decide ((attribution16.drop 4).take 1 = ["לוט"]) else
  false

theorem textualCase (d : Bool) :
    (participant «lot» = true ∧
     participant «daughters-of-lot» = true) ∧
    ((inPassage «rabbi-yosei-b-rav-honi» = true ∧
     (words.drop 20).take 7 = ["לומר", "שבשכבה", "לא", "ידע", "אבל", "בקומה", "ידע"]) ∧
    (culpable false d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (participant «lot» = true ∧
     participant «daughters-of-lot» = true) ∧
    ((inPassage «rabbi-yosei-b-rav-honi» = true ∧
     (words.drop 36).take 5 = ["דלפניא", "אחרינא", "לא", "איבעי", "למישתי"]) ∧
    (culpable true d = d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LotKnewWhenSheRose
