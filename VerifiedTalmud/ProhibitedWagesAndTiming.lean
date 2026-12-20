import VerifiedTalmud.Catalog
/-! 62b:3, 62b:6–7, 62b:9–12. Compare the severity of the ban on benefit with the lighter status concerning impurity. The wheat received as hire in the case put to Rav Ḥisda illustrates the first test. The court cemetery identifies its contents, while intact grain buried elsewhere can appear to be stolen property. Model just the risk of this misidentification. After Rabbi Yoḥanan’s approval of the school of Rabbi Yannai’s later repayment, the analogy also distinguishes times of transfer. For the gift first, Rabbi Eliezer’s response on 63a places its offering before the later act. -/
namespace Talmud.ProhibitedWagesAndTiming
open Catalog

def paragraph3 : List String := ["איבעיא", "להו", "שכרו", "לסתם", "יינן", "מהו", "מי", "אמרי'", "כיון", "דאיסורא", "חמור", "כדיין", "נסך", "שכרו", "נמי", "אסור", "או", "דלמא", "הואיל", "וטומאתו", "קיל", "אף", "שכרו", "נמי", "קיל"]
def paragraph6 : List String := ["ולקברינהו", "בעינייהו", "מי", "לא", "תנן", "אחד", "אבן", "שנסקל", "בה", "ואחד", "עץ", "שנתלה", "עליו", "ואחד", "סייף", "שנהרג", "בו", "ואחד", "סודר", "שנחנק", "בו", "כולם", "נקברים", "עמו"]
def paragraph7 : List String := ["התם", "דקא", "קברי", "בבי", "דינא", "מוכחא", "מילתא", "דהרוגי", "בית", "דין", "נינהו", "הכא", "לא", "מוכחא", "מילתא", "אימר", "אינש", "גנב", "ואייתי", "קברא", "הכא"]
def paragraph9 : List String := ["וכנגדן", "באתנן", "מותר", "דתניא", "נתן", "לה", "ולא", "בא", "עליה", "בא", "עליה", "ולא", "נתן", "לה", "אתננה", "מותר"]
def paragraph10 : List String := ["נתן", "לה", "ולא", "בא", "עליה", "פשיטא", "כיון", "דלא", "בא", "עליה", "מתנה", "בעלמא", "הוא", "דיהיב", "לה", "ותו", "בא", "עליה", "ולא", "נתן", "לה", "הא", "לא", "יהיב", "לה", "ולא", "מידי", "וכיון", "דלא", "נתן", "לה", "מאי", "אתננה", "מותר"]
def paragraph11 : List String := ["אלא", "הכי", "קאמר", "נתן", "לה", "ואחר", "כך", "בא", "עליה", "או", "בא", "עליה", "ואחר", "כך", "נתן", "לה", "אתננה", "מותר"]
def paragraph12 : List String := ["נתן", "לה", "ואחר", "כך", "בא", "עליה", "לכי", "בא", "עליה"]
def context62bp4 : List String := ["תא", "שמע", "דההוא", "גברא", "דאגר", "ארביה", "לסתם", "יינן", "יהבו", "ליה", "חיטי", "באגרא", "אתא", "לקמיה", "דרב", "חסדא", "א\"ל", "זיל", "קלינהו", "וקברינהו", "בקברי"]
def context62bp8 : List String := ["דבי", "רבי", "ינאי", "יזפי", "פירי", "שביעית", "מעניים", "ופרעו", "להו", "בשמינית", "אתו", "אמרו", "ליה", "לרבי", "יוחנן", "אמר", "להו", "יאות", "הן", "עבדין"]
def context63ap1 : List String := ["ליחול", "עלה", "איסור", "אתנן", "למפרע", "אמר", "רבי", "אליעזר", "כשקדמה", "והקריבתו"]
def words : List String := paragraph3 ++ paragraph6 ++ paragraph7 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

def analogy (useSeverity : Bool) (forbidden impuritySevere : Bool) := if useSeverity then forbidden else impuritySevere
def risk (recognizable intact : Bool) := !recognizable && intact
def beforeLater (gift offered act : Nat) := decide (gift ≤ offered ∧ offered < act)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context62bp4.drop 14).take 2 = ["דרב", "חסדא"]) else
  if p = «rabbi-yannai» then decide ((context62bp8.drop 0).take 3 = ["דבי", "רבי", "ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context62bp8.drop 13).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context63ap1.drop 5).take 3 = ["אמר", "רבי", "אליעזר"]) else
  false

theorem wages (basedOnUse : Bool) :
    (inPassage «rav-chisda» = true ∧
     (context62bp4.drop 8).take 4 = ["יהבו", "ליה", "חיטי", "באגרא"] ∧
     (words.drop 2).take 4 = ["שכרו", "לסתם", "יינן", "מהו"] ∧
     (words.drop 8).take 3 = ["כיון", "דאיסורא", "חמור"] ∧
     (words.drop 18).take 3 = ["הואיל", "וטומאתו", "קיל"]) ∧
    (analogy basedOnUse true false = basedOnUse) := by
  refine ⟨by decide, ?_⟩
  cases basedOnUse <;> decide

theorem burial (known intact : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 46).take 3 = ["כולם", "נקברים", "עמו"] ∧
     (words.drop 50).take 6 = ["דקא", "קברי", "בבי", "דינא", "מוכחא", "מילתא"] ∧
     (words.drop 60).take 4 = ["הכא", "לא", "מוכחא", "מילתא"]) ∧
    (risk known true = !known ∧ risk true intact = false) := by
  refine ⟨by decide, ?_⟩
  cases known <;> cases intact <;> decide

theorem sequence (g o a : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context63ap1.drop 8).take 2 = ["כשקדמה", "והקריבתו"] ∧
     (words.drop 70).take 3 = ["וכנגדן", "באתנן", "מותר"] ∧
     (words.drop 96).take 5 = ["מתנה", "בעלמא", "הוא", "דיהיב", "לה"] ∧
     (words.drop 129).take 7 = ["או", "בא", "עליה", "ואחר", "כך", "נתן", "לה"] ∧
     (words.drop 144).take 3 = ["לכי", "בא", "עליה"]) ∧
    (beforeLater g o a = true → g < a ∧ beforeLater g a a = false) := by
  refine ⟨by decide, ?_⟩
  simp [beforeLater] <;> omega

end Talmud.ProhibitedWagesAndTiming
