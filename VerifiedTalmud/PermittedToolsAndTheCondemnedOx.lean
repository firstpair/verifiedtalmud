import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56b:11–16. After the teaching of Rabbi Abbahu in Rabbi Elazar’s name the discussion asks what the eating clause still supplies. Test Mar Zutra’s proposed distinction by assuming each edge is fit for slaughter. None removes the restriction on the condemned animal’s flesh. One reading has the owner clause available. The others employ it elsewhere and extend the object marker to what accompanies flesh. The following discussion of declining to expound that marker reports Shimon HaAmmassoni or alternatively Nehemya HaAmmassoni. -/
namespace Talmud.PermittedToolsAndTheCondemnedOx
open Catalog

def paragraph11 : List String := ["הני", "מילי", "היכא", "דנפקא", "לן", "איסור", "אכילה", "מלא", "יאכל", "הכא", "איסור", "אכילה", "מסקול", "יסקל", "נפקא", "דאי", "ס\"ד", "לאיסור", "הנאה", "הוא", "דכתיב", "נכתוב", "קרא", "לא", "יהנה"]
def paragraph12 : List String := ["אי", "נמי", "לא", "יאכל", "את", "בשרו", "למה", "לי", "אע\"ג", "דשחטיה", "כעין", "בשר", "אסור"]
def paragraph13 : List String := ["מתקיף", "לה", "מר", "זוטרא", "ואימא", "ה\"מ", "היכא", "דבדק", "צור", "ושחט", "בה", "דמיחזי", "כסקילה", "אבל", "שחטיה", "בסכין", "לא", "מידי", "סכין", "באורייתא", "כתיב", "ועוד", "תניא", "בכל", "שוחטין", "בין", "בצור", "בין", "בזכוכית", "בין", "בקרומית", "של", "קנה"]
def paragraph14 : List String := ["והשתא", "דנפקא", "לן", "איסור", "אכילה", "ואיסור", "הנאה", "תרוייהו", "מלא", "יאכל", "האי", "בעל", "השור", "נקי", "למאי", "אתא", "להנאת", "עורו", "סלקא", "דעתך", "אמינא", "לא", "יאכל", "את", "בשרו", "כתיב", "בשרו", "אסור", "ועורו", "מותר"]
def paragraph15 : List String := ["ולהנך", "תנאי", "דמפקי", "ליה", "האי", "בעל", "השור", "נקי", "לחצי", "כופר", "ולדמי", "ולדות", "הנאת", "עורו", "מנא", "להו"]
def paragraph16 : List String := ["מאת", "בשרו", "את", "הטפל", "לבשרו", "ואידך"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context56bp10 : List String := ["דא\"ר", "אבהו", "א\"ר", "אלעזר", "כל", "מקום", "שנאמר", "לא", "יאכל", "לא", "תאכל", "ולא", "תאכלו", "אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה", "עד", "שיפרט", "לך", "הכתוב", "כדרך", "שפרט", "לך", "בנבילה"]
def context56bp13 : List String := ["מתקיף", "לה", "מר", "זוטרא", "ואימא", "ה\"מ", "היכא", "דבדק", "צור", "ושחט", "בה", "דמיחזי", "כסקילה", "אבל", "שחטיה", "בסכין", "לא", "מידי", "סכין", "באורייתא", "כתיב", "ועוד", "תניא", "בכל", "שוחטין", "בין", "בצור", "בין", "בזכוכית", "בין", "בקרומית", "של", "קנה"]
def context57ap1 : List String := ["את", "לא", "דריש", "כדתניא", "שמעון", "העמסוני", "ואמרי", "לה", "נחמיה", "העמסוני", "היה", "דורש", "כל", "אתין", "שבתורה", "כיון", "שהגיע", "(דברים", "ו,", "יג)", "לאת", "ה'", "אלהיך", "תירא", "פירש"]
inductive Blade where
  | knife | flint | glass | reed
  deriving DecidableEq
def applies (condemned : Bool) (_tool : Blade) := condemned
def hideRule (freeClause expandsEt : Bool) := freeClause || expandsEt
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context56bp10.drop 0).take 2 = ["דא\"ר", "אבהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context56bp10.drop 2).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «mar-zutra» then decide ((context56bp13.drop 2).take 2 = ["מר", "זוטרא"]) else
  if p = «shimon-haamasoni» then decide ((context57ap1.drop 4).take 2 = ["שמעון", "העמסוני"]) else
  if p = «nehemya-haammassoni» then decide ((context57ap1.drop 8).take 2 = ["נחמיה", "העמסוני"]) else
  false

theorem textualCase (t : Blade) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 10).take 5 = ["איסור", "אכילה", "מסקול", "יסקל", "נפקא"] ∧
     (words.drop 33).take 5 = ["אע\"ג", "דשחטיה", "כעין", "בשר", "אסור"] ∧
     (words.drop 55).take 4 = ["מידי", "סכין", "באורייתא", "כתיב"] ∧
     (words.drop 63).take 8 = ["בין", "בצור", "בין", "בזכוכית", "בין", "בקרומית", "של", "קנה"]) ∧
    (applies true t = true ∧ applies false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f e : Bool) :
    (inPassage «shimon-haamasoni» = true ∧
     inPassage «nehemya-haammassoni» = true ∧
     (words.drop 97).take 4 = ["בשרו", "אסור", "ועורו", "מותר"] ∧
     (words.drop 109).take 4 = ["לחצי", "כופר", "ולדמי", "ולדות"] ∧
     (words.drop 119).take 4 = ["את", "הטפל", "לבשרו", "ואידך"]) ∧
    (((context57ap1.drop 0).take 3 = ["את", "לא", "דריש"]) ∧ (hideRule true false = hideRule false true ∧ (hideRule f e = false ↔ f = false ∧ e = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

end Talmud.PermittedToolsAndTheCondemnedOx
