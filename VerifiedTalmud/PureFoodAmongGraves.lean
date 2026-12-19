import VerifiedTalmud.Catalog
/-! 31a:1–2, 31a:3–4, 31a:5–6, 31a:10–11, 31a:12. Assume the enclosure protects the priest. The two alternatives for the loaf both work, yet neither protects a priest who lacks the enclosure. Combine the material condition with the proposed manner of drawing the food back to avoid overshadowing. On the initial distinction, hold incidental benefit absent. The status of the act itself then determines whether prohibited benefit is obtained. The argument later offers other readings. Compare first tithe needing removal of its contribution with second tithe or consecrated property needing redemption, with other conditions satisfied. Since demai may be fed to the poor, the capacity to renounce assets suffices for the possibility test. -/
namespace Talmud.PureFoodAmongGraves
open Catalog

def paragraph1 : List String := ["מערבין", "לכהן", "טהור", "בתרומה", "טהורה", "בקבר", "היכי", "אזיל", "בשידה", "תיבה", "ומגדל"]
def paragraph2 : List String := ["והא", "כיון", "דאחתא", "איטמיא", "לה", "בשלא", "הוכשרה", "או", "שנילושה", "במי", "פירות"]
def paragraph3 : List String := ["והיכי", "מייתי", "לה", "בפשוטי", "כלי", "עץ", "דלא", "מקבלי", "טומאה"]
def paragraph4 : List String := ["והא", "קא", "מאהיל", "דמייתי", "לה", "אחוריה"]
def paragraph5 : List String := ["אי", "הכי", "מ\"ט", "דרבנן", "קסברי", "אסור", "לקנות", "בית", "באיסורי", "הנאה"]
def paragraph6 : List String := ["מכלל", "דר'", "יהודה", "סבר", "מותר", "קסבר", "מצות", "לאו", "ליהנות", "ניתנו"]
def paragraph10 : List String := ["מתני׳", "מערבין", "בדמאי", "ובמעשר", "ראשון", "שנטלה", "תרומתו", "ובמעשר", "שני", "והקדש", "שנפדו", "והכהנים", "בחלה"]
def paragraph11 : List String := ["אבל", "לא", "בטבל", "ולא", "במעשר", "ראשון", "שלא", "נטלה", "תרומתו", "ולא", "במעשר", "שני", "והקדש", "שלא", "נפדו:"]
def paragraph12 : List String := ["גמ׳", "דמאי", "הא", "לא", "חזי", "ליה", "מיגו", "דאי", "בעי", "מפקר", "להו", "לנכסיה", "והוי", "עני", "וחזו", "ליה", "השתא", "נמי", "חזי", "ליה", "דתנן", "מאכילין", "את", "העניים", "דמאי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph10 ++ paragraph11 ++ paragraph12
def context30bp19 : List String := ["והא", "דתניא", "רבי", "יהודה", "אומר"]
def context31ap6 : List String := ["מכלל", "דר'", "יהודה", "סבר", "מותר", "קסבר", "מצות", "לאו", "ליהנות", "ניתנו"]
def access (sheltered unprepared fruitJuice : Bool) := sheltered && (unprepared || fruitJuice)
def retrieve (plainWood behind : Bool) := plainWood && behind
def benefit (ritual counts incidental : Bool) := !ritual || counts || incidental
def acceptable (firstTithe titheTaken redeemed : Bool) := if firstTithe then titheTaken else redeemed
def potential (poor mayRenounce : Bool) := poor || mayRenounce
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context30bp19.drop 2).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem priestAndLoaf  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 3 = ["בשידה", "תיבה", "ומגדל"] ∧
     (words.drop 16).take 6 = ["בשלא", "הוכשרה", "או", "שנילושה", "במי", "פירות"]) ∧
    (access true true false = true ∧ access true false true = true ∧ access false true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem rearward  :
    ((words.drop 25).take 3 = ["בפשוטי", "כלי", "עץ"] ∧
     (words.drop 34).take 3 = ["דמייתי", "לה", "אחוריה"]) ∧
    (retrieve true false = false ∧ retrieve true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem ritual  :
    ((words.drop 42).take 5 = ["אסור", "לקנות", "בית", "באיסורי", "הנאה"] ∧
     (words.drop 53).take 4 = ["מצות", "לאו", "ליהנות", "ניתנו"]) ∧
    (((context31ap6.drop 1).take 3 = ["דר'", "יהודה", "סבר"]) ∧ (benefit true true false = true ∧ benefit true false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem titheOrRedemption (x y : Bool) :
    ((words.drop 60).take 4 = ["ובמעשר", "ראשון", "שנטלה", "תרומתו"] ∧
     (words.drop 79).take 6 = ["ולא", "במעשר", "שני", "והקדש", "שלא", "נפדו:"]) ∧
    (acceptable true x y = x ∧ acceptable false x y = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem demai  :
    ((words.drop 94).take 5 = ["מפקר", "להו", "לנכסיה", "והוי", "עני"]) ∧
    (potential false true = potential true false ∧ potential false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PureFoodAmongGraves
