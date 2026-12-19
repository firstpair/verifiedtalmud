import VerifiedTalmud.Catalog
/-! 31a:12–16. Separate sequential collisions from a common cause. Assume an effective warning in time, as with the barrel carrier. Such warning exempts on either reading of opportunity to rise. Compare Rabbi Yoḥanan with Rav Naḥman bar Yitzḥak, assuming time to warn. An exemption even with time to rise teaches something under both tests. They differ only without that time and without warning. -/
namespace Talmud.WarningsInAChainOfFalls
open Catalog

def paragraph12 : List String := ["הא", "קמ\"ל", "דאע\"ג", "דעמד", "לפוש", "כי", "קאמר", "לו", "לבעל", "חבית", "עמוד", "פטור"]
def paragraph13 : List String := ["ת\"ש", "הקדרין", "והזגגין", "שהיו", "מהלכין", "זה", "אחר", "זה", "נתקל", "הראשון", "ונפל", "ונתקל", "השני", "בראשון", "והשלישי", "בשני", "ראשון", "חייב", "בנזקי", "שני", "ושני", "חייב", "בנזקי", "שלישי", "ואם", "מחמת", "ראשון", "נפלו", "ראשון", "חייב", "בנזקי", "כולם", "ואם", "הזהירו", "זה", "את", "זה", "פטורין", "מאי", "לאו", "שלא", "היה", "להן", "לעמוד"]
def paragraph14 : List String := ["לא", "שהיה", "להן", "לעמוד"]
def paragraph15 : List String := ["אבל", "לא", "היה", "להם", "לעמוד", "מאי", "פטור", "אי", "הכי", "אדתני", "סיפא", "אם", "הזהירו", "זה", "את", "זה", "פטור", "לפלוג", "וליתני", "בדידה", "במה", "דברים", "אמורים", "שהיה", "להן", "לעמוד", "אבל", "לא", "היה", "להן", "לעמוד", "פטורין"]
def paragraph16 : List String := ["הא", "קמ\"ל", "דאע\"ג", "דהיה", "להן", "לעמוד", "כי", "הזהירו", "זה", "את", "זה", "פטורין"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context31ap5 : List String := ["גמ׳", "אמר", "רבי", "יוחנן", "לא", "תימא", "מתני'", "ר'", "מאיר", "היא", "דאמר", "נתקל", "פושע", "הוא", "וחייב", "אלא", "אפילו", "לרבנן", "דאמרי", "אנוס", "הוא", "ופטור", "הכא", "חייב", "שהיה", "לו", "לעמוד", "ולא", "עמד"]
def context31ap6 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "אפילו", "תימא", "לא", "היה", "לו", "לעמוד", "היה", "לו", "להזהיר", "ולא", "הזהיר"]
def pays (warningGround couldRise warned : Bool) :=
  !warned && (couldRise || warningGround)
def sourceOfThird (allFromFirst : Bool) := if allFromFirst then 1 else 2
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context31ap5.drop 1).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context31ap6.drop 0).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (common rule couldRise : Bool) :
    ((words.drop 2).take 3 = ["דאע\"ג", "דעמד", "לפוש"] ∧
     (words.drop 10).take 2 = ["עמוד", "פטור"] ∧
     (words.drop 28).take 16 = ["ראשון", "חייב", "בנזקי", "שני", "ושני", "חייב", "בנזקי", "שלישי", "ואם", "מחמת", "ראשון", "נפלו", "ראשון", "חייב", "בנזקי", "כולם"] ∧
     (words.drop 44).take 6 = ["ואם", "הזהירו", "זה", "את", "זה", "פטורין"]) ∧
    ((sourceOfThird common = 1 ↔ common = true) ∧ pays rule couldRise true = false) := by
  refine ⟨by decide, ?_⟩
  cases common <;> cases rule <;> cases couldRise <;> decide

theorem consequence (couldRise warned : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 56).take 4 = ["לא", "שהיה", "להן", "לעמוד"] ∧
     (words.drop 60).take 6 = ["אבל", "לא", "היה", "להם", "לעמוד", "מאי"] ∧
     (words.drop 94).take 10 = ["דאע\"ג", "דהיה", "להן", "לעמוד", "כי", "הזהירו", "זה", "את", "זה", "פטורין"]) ∧
    (pays true couldRise warned ≠ pays false couldRise warned ↔ couldRise = false ∧ warned = false) := by
  refine ⟨by decide, ?_⟩
  cases couldRise <;> cases warned <;> decide

end Talmud.WarningsInAChainOfFalls
