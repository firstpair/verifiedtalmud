import VerifiedTalmud.Catalog
/-! 82b:8, 82b:9–10, 82b:11. In Abaye’s question to Rav Yosef about Sumakhos, hold one lapse and two units fixed. A model requiring separate bodies differs from counting every unit precisely when there is no bodily distinction. Keep the repeated language of the mixed-species case. Separate warnings already explain repeated liability by the nazirite precedent. Under one warning the general multiplicity premise becomes decisive. This is the attempted argument. The reply contrasts two kinds of mixture with Rabbi Yoshiya’s conjunction. With the grape seed fixed, either grain alone separates the resulting scope rules. That supplies content independent of the number of penalties. -/
namespace Talmud.TwoMeasuresDuringOneLapse
open Catalog

def paragraph8 : List String := ["או", "דלמא", "קסבר", "סומכוס", "אכל", "שני", "זיתי", "חלב", "בהעלם", "אחד", "אינו", "חייב", "אלא", "אחת", "והכא", "היינו", "טעמא", "הואיל", "וגופין", "מוחלקין", "א\"ל", "אין", "קסבר", "אכל", "שני", "זיתי", "חלב", "בהעלם", "אחד", "חייב", "שתי", "חטאות"]
def paragraph9 : List String := ["ממאי", "מדתנן", "הזורע", "כלאים", "כלאים", "לוקה", "מאי", "לוקה", "אילימא", "לוקה", "אחת", "פשיטא", "ועוד", "מאי", "כלאים", "כלאים", "אלא", "פשיטא", "ב'", "מלקיות"]
def paragraph10 : List String := ["במאי", "עסקינן", "אילימא", "בזה", "אחר", "זה", "ובשתי", "התראות", "תנינא", "נזיר", "שהיה", "שותה", "יין", "כל", "היום", "אינו", "חייב", "אלא", "אחת", "אמרו", "לו", "אל", "תשתה", "והוא", "שותה", "אל", "תשתה", "והוא", "שותה", "חייב", "על", "כל", "אחת", "ואחת", "אלא", "פשיטא", "בבת", "אחת", "ובהתראה", "אחת"]
def paragraph11 : List String := ["מני", "אילימא", "רבנן", "דפליגי", "עליה", "דסומכוס", "השתא", "ומה", "התם", "דגופין", "מוחלקין", "פטרי", "רבנן", "הכא", "לכ\"ש"]
def context82bp5 : List String := ["שחטה", "ואת", "בת", "בתה", "[וכו']:", "א\"ל", "אביי", "לרב", "יוסף", "מאי", "טעמא", "דסומכוס"]
def context82bp13 : List String := ["ולאפוקי", "מדרבי", "יאשיה", "דאמר", "רבי", "יאשיה", "עד", "שיזרע", "חטה", "ושעורה", "וחרצן", "במפולת", "יד", "קמ\"ל", "דכי", "זרע", "חטה", "וחרצן", "ושעורה", "וחרצן", "נמי", "מחייב"]
def context82bp12 : List String := ["אלא", "לאו", "סומכוס", "היא", "לא", "לעולם", "רבנן", "ומילתא", "אגב", "אורחיה", "קמ\"ל", "דאיכא", "תרי", "גווני", "כלאים"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def countTwo (separate double : Bool) := if separate || double then 2 else 1
def mixtures (wheat barley together : Bool) := if together then wheat && barley else wheat || barley

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context82bp5.drop 6).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context82bp5.drop 7).take 2 = ["לרב", "יוסף"]) else
  if p = «sumkhos» then decide ((words.drop 3).take 1 = ["סומכוס"]) else
  if p = «rabbi-yoshiah» then decide ((context82bp13.drop 2).take 1 = ["יאשיה"]) else
  false

theorem whyTwo (bodies : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 10).take 10 = ["אינו", "חייב", "אלא", "אחת", "והכא", "היינו", "טעמא", "הואיל", "וגופין", "מוחלקין"] ∧
     (words.drop 29).take 3 = ["חייב", "שתי", "חטאות"]) ∧
    (countTwo bodies false ≠ countTwo bodies true ↔ bodies = false) := by
  refine ⟨by decide, ?_⟩
  cases bodies <;> decide

theorem warning (warnings disputed : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 45).take 3 = ["מאי", "כלאים", "כלאים"] ∧
     (words.drop 86).take 6 = ["אלא", "פשיטא", "בבת", "אחת", "ובהתראה", "אחת"]) ∧
    ((countTwo warnings true ≠ countTwo warnings false ↔ warnings = false) ∧ countTwo true disputed = 2) := by
  refine ⟨by decide, ?_⟩
  cases warnings <;> cases disputed <;> decide

theorem alternative (wheat barley : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (context82bp12.drop 11).take 4 = ["דאיכא", "תרי", "גווני", "כלאים"] ∧
     (words.drop 98).take 9 = ["השתא", "ומה", "התם", "דגופין", "מוחלקין", "פטרי", "רבנן", "הכא", "לכ\"ש"]) ∧
    (mixtures wheat barley true ≠ mixtures wheat barley false ↔ wheat ≠ barley) := by
  refine ⟨by decide, ?_⟩
  cases wheat <;> cases barley <;> decide

end Talmud.TwoMeasuresDuringOneLapse
