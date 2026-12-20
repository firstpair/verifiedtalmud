import VerifiedTalmud.Catalog
import VerifiedTalmud.BuyerWorkerAndThreshingOx
/-! 89a:1–2, 89a:3–4, 89a:5–6, 89a:9–10, 89a:11–12, 89a:13. Reuse the previous side’s model for human and ox on attached or detached produce. The exchange of roles supplies exactly the missing entitlement in each column, without changing the starting cases. Even at a final work stage, milking, churning and making cheese lack the ground-produce condition. The broader wording of standing crops does not erase this condition. Distinguish performing the finishing work from pulling up something in the course of weeding. The latter can detach plants while failing the former test. After Rav Pappa addresses the earlier tithing example, the next baraita raises the dough stage. Test the interim suggestion that a completion threshold depends on the levy being in force. The fourteen years separate those assumptions. Use completion of the applicable processing stage, separately from actual payment of a levy. With ground produce and final field work fixed, reaching either stated endpoint closes this eating window. The continuation distinguishes preparing the person from changing the produce. Varying appetite does not resolve the separate question of applying heat to the fruit. -/
namespace Talmud.ThresholdsForEatingAtWork
open Catalog

set_option maxRecDepth 4096

def paragraph1 : List String := ["מכדי", "כל", "מילי", "איתנהו", "בחסימה", "דילפינן", "שור", "שור", "משבת", "א\"כ", "לכתוב", "רחמנא", "לא", "תדוש", "בחסימה", "שור", "דכתב", "רחמנא", "למה", "לי"]
def paragraph2 : List String := ["לאקושי", "חוסם", "לנחסם", "ונחסם", "לחוסם", "מה", "חוסם", "אוכל", "במחובר", "אף", "נחסם", "אוכל", "במחובר", "ומה", "נחסם", "אוכל", "בתלוש", "אף", "חוסם", "אוכל", "בתלוש"]
def paragraph3 : List String := ["ת\"ר", "דיש", "מה", "דיש", "מיוחד", "דבר", "שגידולי", "קרקע", "(ובשעת", "גמר", "מלאכה)", "ופועל", "אוכל", "בו", "אף", "כל", "שגידולי", "קרקע", "פועל", "אוכל", "בו", "יצא", "החולב", "והמחבץ", "והמגבן", "שאין", "גידולי", "קרקע", "ואין", "פועל", "אוכל", "בו"]
def paragraph4 : List String := ["למה", "לי", "(דברים", "כג,", "כה)", "מכי", "תבא", "בכרם", "רעך", "נפקא", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "וכתיב", "קמה", "לרבות", "כל", "בעלי", "קמה", "לרבות", "נמי", "מידי", "דלאו", "גדולי", "קרקע", "נינהו", "קמ\"ל"]
def paragraph5 : List String := ["תניא", "אידך", "דיש", "מה", "דיש", "מיוחד", "דבר", "שבשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו", "אף", "כל", "שהוא", "בשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו", "יצא", "המנכש", "בשומים", "ובבצלים", "הואיל", "ואין", "גמר", "מלאכה", "אין", "פועל", "אוכל", "בהם"]
def paragraph6 : List String := ["למה", "לי", "(דברים", "כג,", "כה)", "מואל", "כליך", "לא", "תתן", "נפקא", "לא", "צריכא", "אע\"ג", "דקא", "משליף", "קטיני", "מביני", "אלימי"]
def paragraph9 : List String := ["תניא", "אידך", "דיש", "מה", "דיש", "מיוחד", "דבר", "שלא", "נגמרה", "מלאכתו", "לחלה", "ופועל", "אוכל", "בו", "אף", "כל", "דבר", "שלא", "נגמרה", "מלאכתו", "לחלה", "פועל", "אוכל", "בו", "יצא", "הלש", "והמקטף", "והאופה", "שנגמרה", "מלאכתו", "לחלה", "דאין", "פועל", "אוכל", "בו", "והלא", "נגמרה", "מלאכתו", "למעשר"]
def paragraph10 : List String := ["לא", "קשיא", "בחוצה", "לארץ", "עסקינן", "דליכא", "מעשר", "אי", "הכי", "חלה", "נמי", "ליכא", "אלא", "לעולם", "בארץ", "ולא", "קשיא", "בשבע", "שכיבשו", "ובשבע", "שחילקו", "דאמר", "מר", "שבע", "שכיבשו", "ושבע", "שחילקו", "נתחייבו", "בחלה", "ולא", "נתחייבו", "במעשר"]
def paragraph11 : List String := ["מידי", "מעשר", "קא", "גרים", "גמר", "מלאכה", "קא", "גרים"]
def paragraph12 : List String := ["אלא", "אמר", "רבינא", "כרוך", "ותני", "דיש", "מה", "דיש", "מיוחד", "דבר", "שלא", "נגמר", "מלאכתו", "למעשר", "ולחלה", "ופועל", "אוכל", "בו", "אף", "כל", "שלא", "נגמר", "מלאכתו", "למעשר", "ולחלה", "פועל", "אוכל", "בו"]
def paragraph13 : List String := ["איבעיא", "להו", "פועל", "מהו", "שיהבהב", "באור", "ויאכל", "מי", "הוי", "כענבים", "ודבר", "אחר", "או", "לא", "תא", "שמע", "רשאי", "בעה\"ב", "להשקות", "פועלים", "יין", "כדי", "שלא", "יאכלו", "ענבים", "הרבה", "רשאין", "פועלין", "לטבל", "פיתם", "בציר", "כדי", "שיאכלו", "ענבים", "הרבה"]
def context89ap8 : List String := ["והתניא", "הבודל", "בתמרים", "ובגרוגרות", "פועל", "אוכל", "בו", "אמר", "רב", "פפא", "כי", "תניא", "ההיא", "בתוחלני"]
def context88bp17 : List String := ["רבינא", "אמר", "לא", "אדם", "בתלוש", "ולא", "שור", "במחובר", "צריכי", "קראי", "דכתי'", "(דברים", "כה,", "ד)", "לא", "תחסום", "שור", "בדישו"]
def context89ap7 : List String := ["תניא", "אידך", "דיש", "מה", "דיש", "מיוחד", "דבר", "שלא", "נגמרה", "מלאכתו", "למעשר", "פועל", "אוכל", "בו", "אף", "כל", "שלא", "נגמרה", "מלאכתו", "למעשר", "פועל", "אוכל", "בו", "יצא", "הבודל", "בתמרים", "ובגרוגרות", "הואיל", "ונגמרה", "מלאכתו", "למעשר", "אין", "פועל", "אוכל", "בו"]
def context89bp1 : List String := ["לאכשורי", "גברא", "לא", "קמיבעיא", "לן", "כי", "קמיבעיא", "לן", "לאכשורי", "פירא", "מאי", "ת\"ש", "פועלין", "אוכלין", "ענבים", "בראשי", "אומניות", "שלהם", "ובלבד", "שלא", "יהבהבו", "באור"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

def eligible (ground closing titheComplete doughComplete : Bool) :=
  ground && closing && !titheComplete && !doughComplete
def relevant (levyApplies done : Bool) := levyApplies && done
def effectOnProduce (changesProduce _appetite : Bool) := changesProduce

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 234).take 2 = ["אמר", "רבינא"]) else
  if p = «rav-pappa» then decide ((context89ap8.drop 7).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem bothDirections (person attached : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (context88bp17.drop 14).take 4 = ["לא", "תחסום", "שור", "בדישו"] ∧
     (words.drop 15).take 5 = ["שור", "דכתב", "רחמנא", "למה", "לי"] ∧
     (words.drop 20).take 5 = ["לאקושי", "חוסם", "לנחסם", "ונחסם", "לחוסם"]) ∧
    (BuyerWorkerAndThreshingOx.expanded person attached = true ∧ BuyerWorkerAndThreshingOx.base person attached ≠ BuyerWorkerAndThreshingOx.base (!person) attached) := by
  refine ⟨by decide, ?_⟩
  cases person <;> cases attached <;> decide

theorem soil (closing t h : Bool) :
    ((words.drop 62).take 7 = ["יצא", "החולב", "והמחבץ", "והמגבן", "שאין", "גידולי", "קרקע"] ∧
     (words.drop 94).take 8 = ["לרבות", "נמי", "מידי", "דלאו", "גדולי", "קרקע", "נינהו", "קמ\"ל"]) ∧
    (eligible false closing t h = false ∧ eligible true true false false = true) := by
  refine ⟨by decide, ?_⟩
  cases closing <;> cases t <;> cases h <;> decide

theorem thinning (t h : Bool) :
    ((words.drop 124).take 8 = ["יצא", "המנכש", "בשומים", "ובבצלים", "הואיל", "ואין", "גמר", "מלאכה"] ∧
     (words.drop 148).take 6 = ["אע\"ג", "דקא", "משליף", "קטיני", "מביני", "אלימי"]) ∧
    (eligible true false t h = false ∧ (eligible true true t h = true ↔ t = false ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> decide

theorem twoLevyDates (finished : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context89ap7.drop 7).take 4 = ["שלא", "נגמרה", "מלאכתו", "למעשר"] ∧
     (words.drop 178).take 4 = ["יצא", "הלש", "והמקטף", "והאופה"] ∧
     (words.drop 216).take 9 = ["שבע", "שכיבשו", "ושבע", "שחילקו", "נתחייבו", "בחלה", "ולא", "נתחייבו", "במעשר"]) ∧
    ((relevant true finished ≠ relevant false finished ↔ finished = true) ∧ 7+7 = 14) := by
  refine ⟨by decide, ?_⟩
  cases finished <;> decide

theorem combined (tithe dough : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 225).take 8 = ["מידי", "מעשר", "קא", "גרים", "גמר", "מלאכה", "קא", "גרים"] ∧
     (words.drop 243).take 5 = ["שלא", "נגמר", "מלאכתו", "למעשר", "ולחלה"]) ∧
    (eligible true true tithe dough = false ↔ tithe = true ∨ dough = true) := by
  refine ⟨by decide, ?_⟩
  cases tithe <;> cases dough <;> decide

theorem appetite (fruit craving : Bool) :
    ((context89bp1.drop 5).take 6 = ["כי", "קמיבעיא", "לן", "לאכשורי", "פירא", "מאי"] ∧
     (words.drop 263).take 5 = ["פועל", "מהו", "שיהבהב", "באור", "ויאכל"] ∧
     (words.drop 287).take 5 = ["רשאין", "פועלין", "לטבל", "פיתם", "בציר"]) ∧
    (effectOnProduce fruit true = effectOnProduce fruit false ∧ effectOnProduce true craving ≠ effectOnProduce false craving) := by
  refine ⟨by decide, ?_⟩
  cases fruit <;> cases craving <;> decide

end Talmud.ThresholdsForEatingAtWork
