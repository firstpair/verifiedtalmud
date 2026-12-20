import VerifiedTalmud.Catalog
/-! 32b:1, 32b:5–6, 32b:7–8, 32b:9. Rava’s argument on the previous side treats the rule for dedications as already accounted for before and after transfer to a priest. Among proposed targets, the shared redemption term then selects tithe. Distinguish availability for standing and valuation from capacity to transfer sanctity. In the post-slaughter case a difference over standing changes the possibility only if the second condition holds. After the argument about diminished capacity, Rav Ashi’s reading retains both prohibitions. A sale-only formula would still leave room for redemption because its proceeds pass to the sacred domain. Compare a priest, another Israelite and a gentile for sharing the blemished firstborn. The reported extension changes the result only for the last under Beit Hillel. -/
namespace Talmud.SaleRedemptionAndSharingTheMeat
open Catalog

def paragraph1 : List String := ["יגאל", "דכתב", "רחמנא", "למה", "לי", "אם", "אינו", "ענין", "לחרמים", "תנהו", "ענין", "למעשר", "אימא", "תנהו", "ענין", "לבכור", "מעשר", "גאולה", "כמותו"]
def paragraph5 : List String := ["הניחא", "למ\"ד", "קדשי", "מזבח", "היו", "בכלל", "העמדה", "והערכה", "אלא", "למ\"ד", "קדשי", "מזבח", "לא", "היו", "בכלל", "העמדה", "והערכה", "מאי", "איכא", "למימר"]
def paragraph6 : List String := ["אנן", "הכי", "קאמרינן", "מי", "איכא", "דמחיים", "לא", "מיפריק", "ולאחר", "שחיטה", "מיפריק", "אלמה", "לא", "מחיים", "דאלימא", "קדושתיה", "לא", "מיפריק", "לאחר", "שחיטה", "דאקיל", "ליה", "קדושתיה", "מיפריק"]
def paragraph7 : List String := ["ולא", "כל", "דכן", "הוא", "ומה", "מחיים", "דאלים", "למיתפס", "פדיונו", "לא", "מיפריק", "לאחר", "שחיטה", "דלא", "אלים", "למיתפס", "פדיונו", "מיפריק", "אלא", "ש\"מ", "לא", "יגאל", "לא", "ימכר", "הוא"]
def paragraph8 : List String := ["ולכתוב", "רחמנא", "לא", "ימכר", "אי", "כתב", "רחמנא", "לא", "ימכר", "הוה", "אמינא", "איזדבוני", "הוא", "דלא", "מזדבן", "דקא", "עביד", "עובדין", "דחול", "אבל", "איפרוקי", "מיפריק", "דהא", "עיילי", "דמיו", "להקדש", "להכי", "כתב", "רחמנא", "לא", "יגאל", "דלא", "איזדבוני", "מיזדבן", "ולא", "איפרוקי", "מיפריק:"]
def paragraph9 : List String := ["מתני׳", "בש\"א", "לא", "ימנה", "ישראל", "עם", "הכהן", "לבכור", "וב\"ה", "מתירין", "ואפי'", "עובד", "כוכבים:"]
def context32ap24 : List String := ["רבא", "אמר", "לא", "יגאל", "דחרמים", "לא", "צריך", "דאיתנהו", "היכא", "אי", "בי", "בעלים", "הקדש", "נינהו", "אי", "בי", "כהן", "חולין", "נינהו"]
def context32ap25 : List String := ["דתניא", "חרמים", "כל", "זמן", "שהן", "בבית", "בעלים", "הרי", "הן", "כהקדש", "לכל", "דבריהם", "שנאמר", "(ויקרא", "כז,", "כח)", "כל", "חרם", "קדש", "קדשים", "הוא", "לה'", "נתנן", "לכהן", "הרי", "הן", "כחולין", "לכל", "דבריהם", "שנאמר", "(במדבר", "יח,", "יד)", "כל", "חרם", "בישראל", "לך", "יהיה", "לא"]
def context32bp2 : List String := ["רב", "אשי", "אמר", "לא", "יגאל", "דמעשר", "לא", "ימכר", "הוא", "אמר", "רב", "אשי", "מנא", "אמינא", "לה", "דכתיב", "(ויקרא", "כז,", "לג)", "והיה", "הוא", "ותמורתו", "יהיה", "קודש", "לא", "יגאל"]
def context32bp10 : List String := ["גמ׳", "מתני'", "מני", "ר\"ע", "היא", "דתניא", "בכור", "אין", "נמנין", "עליו", "אלא", "חבורה", "שכולה", "כהנים", "דברי", "בית", "שמאי", "וב\"ה", "אומרים", "אפילו", "זרים", "רבי", "עקיבא", "מתיר", "אפי'", "עובד", "כוכבים"]
def context32bp3 : List String := ["אימתי", "עושה", "תמורה", "מחיים", "אימתי", "אינו", "נגאל", "מחיים", "הא", "לאחר", "שחיטה", "נגאל", "הא", "בעי", "העמדה", "והערכה"]
def words : List String := paragraph1 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

def target (needsRule sameTerm : Bool) := needsRule && sameTerm
def possible (standingRequired alive canTransfer : Bool) := (!standingRequired || alive) && canTransfer
def forbidden (broad redemption : Bool) := !redemption || broad
def invited (priest hillel extension outsider : Bool) := priest || (hillel && (!outsider || extension))

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context32ap24.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rav-ashi» then decide ((context32bp2.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-akiva» then decide ((context32bp10.drop 21).take 3 = ["רבי", "עקיבא", "מתיר"]) else
  false

theorem term (need : Bool) :
    (inPassage «rava» = true ∧
     (context32ap25.drop 22).take 5 = ["נתנן", "לכהן", "הרי", "הן", "כחולין"] ∧
     (words.drop 9).take 3 = ["תנהו", "ענין", "למעשר"] ∧
     (words.drop 16).take 3 = ["מעשר", "גאולה", "כמותו"]) ∧
    (target need true ≠ target need false ↔ need = true) := by
  refine ⟨by decide, ?_⟩
  cases need <;> decide

theorem standing (transfer : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context32bp3.drop 12).take 4 = ["הא", "בעי", "העמדה", "והערכה"] ∧
     (words.drop 27).take 9 = ["אלא", "למ\"ד", "קדשי", "מזבח", "לא", "היו", "בכלל", "העמדה", "והערכה"] ∧
     (words.drop 57).take 6 = ["לאחר", "שחיטה", "דאקיל", "ליה", "קדושתיה", "מיפריק"]) ∧
    (possible true false transfer ≠ possible false false transfer ↔ transfer = true) := by
  refine ⟨by decide, ?_⟩
  cases transfer <;> decide

theorem both (redeem : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 74).take 7 = ["לאחר", "שחיטה", "דלא", "אלים", "למיתפס", "פדיונו", "מיפריק"] ∧
     (words.drop 119).take 6 = ["דלא", "איזדבוני", "מיזדבן", "ולא", "איפרוקי", "מיפריק:"]) ∧
    (forbidden true redeem ≠ forbidden false redeem ↔ redeem = true) := by
  refine ⟨by decide, ?_⟩
  cases redeem <;> decide

theorem diners (h foreignDiner : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 127).take 11 = ["לא", "ימנה", "ישראל", "עם", "הכהן", "לבכור", "וב\"ה", "מתירין", "ואפי'", "עובד", "כוכבים:"]) ∧
    (invited false h true foreignDiner ≠ invited false h false foreignDiner ↔ h = true ∧ foreignDiner = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases foreignDiner <;> decide

end Talmud.SaleRedemptionAndSharingTheMeat
