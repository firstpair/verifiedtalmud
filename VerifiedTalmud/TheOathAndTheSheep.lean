import VerifiedTalmud.Catalog
/-! 63b:9, 63b:21. After Rava describes the bailee’s theft, the comparison of the two references to misappropriation identifies the appearance before the judges as an oath. Other conditions for double payment are fixed. In the school of Ḥizkiya’s proposed limiting argument, a sheep could be added as fit for the altar until the verse itself names it. Once explicit, that example gives no new extension. -/
namespace Talmud.TheOathAndTheSheep
open Catalog

def paragraph9 : List String := ["ומנלן", "דבשבועה"]
def paragraph21 : List String := ["אילו", "כך", "הייתי", "אומר", "מה", "הפרט", "מפורש", "קרב", "לגבי", "מזבח", "אף", "כל", "קרב", "לגבי", "מזבח", "מה", "יש", "לך", "להביא", "שה"]
def context63bp8 : List String := ["דכולי", "עלמא", "מיהת", "אם", "לא", "ימצא", "הגנב", "בטוען", "טענת", "גנב", "כתיב", "מאי", "משמע", "אמר", "רבא", "אם", "לא", "ימצא", "כמה", "שאמר", "אלא", "שהוא", "עצמו", "גנבו", "ישלם", "שנים"]
def context63bp20 : List String := ["נפקא", "ליה", "מדתנא", "דבי", "חזקיה", "דתנא", "דבי", "חזקיה", "יאמר", "שור", "וגניבה", "והכל", "בכלל"]
def context63bp10 : List String := ["דתניא", "(שמות", "כב,", "ז)", "ונקרב", "בעל", "הבית", "אל", "האלהים", "לשבועה", "אתה", "אומר", "לשבועה", "או", "אינו", "אלא", "לדין", "נאמר", "שליחות", "יד", "למטה", "ונאמר", "שליחות", "יד", "למעלה", "מה", "להלן", "לשבועה", "אף", "כאן", "לשבועה"]
def context64ap1 : List String := ["כשהוא", "אומר", "שה", "הרי", "שה", "אמור", "הא", "מה", "אני", "מקיים", "גניבה", "לרבות", "כל", "דבר"]
def words : List String := paragraph9 ++ paragraph21

def double (falseClaim oath : Bool) := falseClaim && oath
def newlyIncluded (already altarFit : Bool) := !already && altarFit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context63bp8.drop 13).take 2 = ["אמר", "רבא"]) else
  if p = «hizkiyah-b-hiyya» then decide ((context63bp20.drop 2).take 3 = ["מדתנא", "דבי", "חזקיה"]) else
  false

theorem oath (claim : Bool) :
    (inPassage «rava» = true ∧
     (context63bp10.drop 25).take 6 = ["מה", "להלן", "לשבועה", "אף", "כאן", "לשבועה"] ∧
     (words.drop 0).take 2 = ["ומנלן", "דבשבועה"]) ∧
    ((double claim true ≠ double claim false ↔ claim = true) ∧ double false true = false) := by
  refine ⟨by decide, ?_⟩
  cases claim <;> decide

theorem sheep (explicitSheep : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (context64ap1.drop 0).take 6 = ["כשהוא", "אומר", "שה", "הרי", "שה", "אמור"] ∧
     (words.drop 6).take 6 = ["מה", "הפרט", "מפורש", "קרב", "לגבי", "מזבח"] ∧
     (words.drop 17).take 5 = ["מה", "יש", "לך", "להביא", "שה"]) ∧
    ((newlyIncluded explicitSheep true = true ↔ explicitSheep = false) ∧ newlyIncluded true false = false) := by
  refine ⟨by decide, ?_⟩
  cases explicitSheep <;> decide

end Talmud.TheOathAndTheSheep
