import VerifiedTalmud.Catalog
/-! 115b:12, 115b:16–17, 115b:18. Rabbi Simon reports Rabbi Yehoshua ben Levi’s limitation. Track only the ancient argument’s two stated premises, coverage and absence of disturbance. This is a textual classification with no claim of physical safety. Shmuel assigns value to fragrance. In the argument, an unpleasant vessel preserves the proposed use of oil for light while frustrating that of wine for fragrance. Code sprinkling as true and pouring out as false. Rabbi Yishmael son of Rabbi Yosei’s first reported compromise agrees with Beit Hillel at home and Beit Shammai in the field. -/
namespace Talmud.NewWineAndRiskOfMisuse
open Catalog

def paragraph12 : List String := ["התם", "נמי", "אפשר", "דמנח", "מידי", "אפומא", "דחביתא", "דשפי", "ליה"]
def paragraph16 : List String := ["הכא", "במאי", "עסקינן", "בחדש", "והא", "ראוי", "לישנו", "אתי", "ביה", "לידי", "תקלה"]
def paragraph17 : List String := ["שמן", "נמי", "אתי", "ביה", "לידי", "תקלה", "דמנח", "בכלי", "מאוס", "יין", "נמי", "מנח", "ליה", "בכלי", "מאוס", "השתא", "לזילוף", "קא", "בעי", "ליה", "בכלי", "מאוס", "קא", "מנח", "ליה"]
def paragraph18 : List String := ["ותקלה", "עצמה", "תנאי", "היא", "דתניא", "חבית", "של", "יין", "של", "תרומה", "שנטמאת", "בית", "שמאי", "אומרים"]
def context115bp10 : List String := ["דעבר", "לה", "במסננת", "כר'", "נחמיה", "דתניא", "מסננת", "יש", "בה", "משום", "גילוי", "אמר", "רבי", "נחמיה", "אימתי", "בזמן", "שהתחתונה", "מגולה", "אבל", "בזמן", "שהתחתונה", "מכוסה", "אף", "על", "פי", "שהעליונה", "מגולה", "אין", "בה", "משום", "גילוי", "לפי", "שארס", "של", "נחש", "דומה", "לספוג", "וצף", "ועומד", "במקומו"]
def context115bp11 : List String := ["לאו", "איתמר", "עלה", "א\"ר", "סימון", "אריב\"ל", "לא", "שנו", "אלא", "שלא", "טרקו", "אבל", "טרקו", "אסור"]
def context115bp15 : List String := ["אמר", "מר", "ובשמן", "לא", "יעשה", "כן", "מפני", "הפסד", "כהן", "מאי", "שנא", "שמן", "דראוי", "להדליק", "יין", "נמי", "ראוי", "לזילוף", "וכי", "תימא", "זילוף", "לאו", "מילתא", "היא", "והאמר", "שמואל", "משום", "רבי", "חייא", "שותין", "מלוג", "בסלע", "ומזלפין", "מלוג", "בשתים"]
def context116ap1 : List String := ["תשפך", "הכל", "וב\"ה", "אומרים", "תעשה", "זילוף", "אמר", "ר'", "ישמעאל", "ב\"ר", "יוסי", "אני", "אכריע", "בבית", "תעשה", "זילוף", "ובשדה", "תשפך", "הכל"]
def words : List String := paragraph12 ++ paragraph16 ++ paragraph17 ++ paragraph18

def textualCondition (covered disturbed : Bool) := covered && !disturbed
def laterUse (forLighting unpleasant : Bool) := forLighting || !unpleasant
def localCompromise (atHome : Bool) := atHome

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((context115bp10.drop 11).take 3 = ["אמר", "רבי", "נחמיה"]) else
  if p = «rabbi-simon» then decide ((context115bp11.drop 3).take 2 = ["א\"ר", "סימון"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((context115bp11.drop 5).take 1 = ["אריב\"ל"]) else
  if p = «shmuel-(amora)» then decide ((context115bp15.drop 24).take 2 = ["והאמר", "שמואל"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((context116ap1.drop 6).take 5 = ["אמר", "ר'", "ישמעאל", "ב\"ר", "יוסי"]) else
  false

theorem qualification (protectedVessel moved : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 7 = ["התם", "נמי", "אפשר", "דמנח", "מידי", "אפומא", "דחביתא"]) ∧
    ((textualCondition protectedVessel false ≠ textualCondition protectedVessel true ↔ protectedVessel = true) ∧ textualCondition false moved = false) := by
  refine ⟨by decide, ?_⟩
  cases protectedVessel <;> cases moved <;> decide

theorem storage (vessel : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 8 = ["בחדש", "והא", "ראוי", "לישנו", "אתי", "ביה", "לידי", "תקלה"] ∧
     (words.drop 35).take 10 = ["השתא", "לזילוף", "קא", "בעי", "ליה", "בכלי", "מאוס", "קא", "מנח", "ליה"]) ∧
    (laterUse true vessel ≠ laterUse false vessel ↔ vessel = true) := by
  refine ⟨by decide, ?_⟩
  cases vessel <;> decide

theorem houses (home : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (context116ap1.drop 0).take 6 = ["תשפך", "הכל", "וב\"ה", "אומרים", "תעשה", "זילוף"] ∧
     (words.drop 45).take 4 = ["ותקלה", "עצמה", "תנאי", "היא"] ∧
     (words.drop 56).take 3 = ["בית", "שמאי", "אומרים"]) ∧
    (localCompromise home ≠ localCompromise (!home) ∧ localCompromise true = true ∧ localCompromise false = false) := by
  refine ⟨by decide, ?_⟩
  cases home <;> decide

end Talmud.NewWineAndRiskOfMisuse
