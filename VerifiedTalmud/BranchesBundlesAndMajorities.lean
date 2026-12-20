import VerifiedTalmud.Catalog
/-! 24a:4, 24a:13, 24a:14–15. The branch is a support from which articles hang. In Rabbi Shimon ben Elazar’s preceding examples compare one unfamiliar unit with a recognizable unit or a pair. Count supports rather than needles. Assume the coins are tied, since scattered coins would not require a crowd. Even a Jewish study hall can have visitors from the other group, so the designation alone need not identify the relevant majority. Compare the stated threshold with the alternative of announcing regardless of majority. The attempted attribution to the Rabbis would establish their agreement with Rabbi Shimon ben Elazar in the second case. Later qualifications remain open. -/
namespace Talmud.BranchesBundlesAndMajorities
open Catalog

def paragraph4 : List String := ["מאי", "בדי", "שוכי", "ואמאי", "קרו", "ליה", "בדי", "דבר", "דתלו", "ביה", "מידי", "בד", "קרו", "ליה", "כי", "ההוא", "דתנן", "התם", "עלה", "אחד", "בבד", "אחד"]
def paragraph13 : List String := ["אלא", "לעולם", "בצרורין", "והכא", "במאי", "עסקינן", "בבתי", "כנסיות", "של", "כנענים", "בתי", "מדרשות", "מאי", "איכא", "למימר", "בתי", "מדרשות", "דידן", "דיתבי", "בהו", "כנענים", "השתא", "דאתית", "להכי", "בתי", "כנסיות", "נמי", "דידן", "דיתבי", "בהו", "כנענים"]
def paragraph14 : List String := ["ת\"ש", "מצא", "בה", "אבידה", "אם", "רוב", "ישראל", "חייב", "להכריז", "אם", "רוב", "כנענים", "אינו", "חייב", "להכריז", "מאן", "שמעת", "ליה", "דאמר", "אזלינן", "בתר", "רובא", "רשב\"א", "שמעת", "מינה", "כי", "קאמר", "רשב\"א", "ברוב", "כנענים", "אבל", "ברוב", "ישראל", "לא"]
def paragraph15 : List String := ["הא", "מני", "רבנן", "היא", "תפשוט", "מינה", "דמודו", "ליה", "רבנן", "לרשב\"א", "ברוב", "כנענים"]
def context24ap3 : List String := ["תניא", "מודה", "ר\"ש", "בן", "אלעזר", "בכלים", "חדשים", "ששבעתן", "העין", "שחייב", "להכריז", "ואלו", "הן", "כלים", "חדשים", "שלא", "שבעתן", "העין", "שאינו", "חייב", "להכריז", "כגון", "בדי", "מחטין", "וצינוריות", "ומחרוזות", "של", "קרדומות", "כל", "אלו", "שאמרו", "אימתי", "מותרים", "בזמן", "שמצאן", "אחד", "אחד", "אבל", "מצאן", "שנים", "שנים", "חייב", "להכריז"]
def context24ap11 : List String := ["ת\"ש", "המוצא", "מעות", "בבתי", "כנסיות", "ובבתי", "מדרשות", "ובכל", "מקום", "שהרבים", "מצויין", "שם", "הרי", "אלו", "שלו", "מפני", "שהבעלים", "מתיאשין", "מהן", "מאן", "שמעת", "ליה", "דאזיל", "בתר", "רובא", "ר\"ש", "בן", "אלעזר", "שמעת", "מינה", "אפילו", "ברוב", "ישראל", "נמי"]
def context24ap12 : List String := ["הב\"ע", "במפוזרין", "אי", "במפוזרין", "מאי", "אריא", "מקום", "שהרבים", "מצויין", "שם", "אפילו", "אין", "הרבים", "מצויין", "שם"]
def context24ap16 : List String := ["אלא", "לעולם", "רשב\"א", "היא", "ואפי'", "ברוב", "ישראל", "נמי", "והכא", "במאי", "עסקי'", "בטמון", "אי", "בטמון", "מאי", "עבידתיה", "גביה", "והתנן", "מצא", "כלי", "באשפה", "מכוסה", "לא", "יגע", "בו", "מגולה", "נוטל", "ומכריז"]
def words : List String := paragraph4 ++ paragraph13 ++ paragraph14 ++ paragraph15

def announce (familiar paired : Bool) := familiar || paired
def determined (labelJewish actualMajority : Bool) := labelJewish == actualMajority
def report (majorityIsrael returnEvenOther : Bool) := majorityIsrael || returnEvenOther

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((context24ap3.drop 3).take 2 = ["בן", "אלעזר"]) else
  false

theorem branches (familiar : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (context24ap3.drop 21).take 4 = ["כגון", "בדי", "מחטין", "וצינוריות"] ∧
     (words.drop 0).take 3 = ["מאי", "בדי", "שוכי"] ∧
     (words.drop 7).take 7 = ["דבר", "דתלו", "ביה", "מידי", "בד", "קרו", "ליה"]) ∧
    ((announce familiar true ≠ announce familiar false ↔ familiar = false) ∧ announce true false = true) := by
  refine ⟨by decide, ?_⟩
  cases familiar <;> decide

theorem building (crowd : Bool) :
    ((context24ap11.drop 5).take 2 = ["ובבתי", "מדרשות"] ∧
     (context24ap12.drop 2).take 2 = ["אי", "במפוזרין"] ∧
     (words.drop 24).take 1 = ["בצרורין"] ∧
     (words.drop 37).take 6 = ["בתי", "מדרשות", "דידן", "דיתבי", "בהו", "כנענים"]) ∧
    ((determined true crowd = true ↔ crowd = true) ∧ determined true false = false) := by
  refine ⟨by decide, ?_⟩
  cases crowd <;> decide

theorem jointPrediction (majority : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (context24ap16.drop 0).take 4 = ["אלא", "לעולם", "רשב\"א", "היא"] ∧
     (words.drop 57).take 11 = ["אם", "רוב", "ישראל", "חייב", "להכריז", "אם", "רוב", "כנענים", "אינו", "חייב", "להכריז"] ∧
     (words.drop 91).take 8 = ["תפשוט", "מינה", "דמודו", "ליה", "רבנן", "לרשב\"א", "ברוב", "כנענים"]) ∧
    (report majority false ≠ report majority true ↔ majority = false) := by
  refine ⟨by decide, ?_⟩
  cases majority <;> decide

end Talmud.BranchesBundlesAndMajorities
