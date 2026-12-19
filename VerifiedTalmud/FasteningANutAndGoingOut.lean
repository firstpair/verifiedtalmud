import VerifiedTalmud.Catalog
/-! 65b:1–2, 65b:7–9, 65b:10. The separate concern attributed to Shmuel’s father suffices without accepting the proposed marriage disqualification. The practice alone does not decide the question. Allow two rationales, preventing extinguishing and unusual carriage. The former can permit only the fire case and the latter only the fastener. The text leaves the question open. Follow the order printed here, with Rabbi Meir allowing the wooden support as wear and Rabbi Yosei prohibiting it. This records the text before discussion of variant attributions. -/
namespace Talmud.FasteningANutAndGoingOut
open Catalog

def paragraph1 : List String := ["פסולות", "לכהונה"]
def paragraph2 : List String := ["לא", "סבר", "כי", "היכי", "דלא", "לילפן", "גופא", "נוכראה"]
def paragraph7 : List String := ["תיבעי", "למ\"ד", "מערימין", "תיבעי", "למאן", "דאמר", "אין", "מערימין"]
def paragraph8 : List String := ["תיבעי", "למאן", "דאמר", "מערימין", "בדליקה", "התם", "הוא", "דאי", "לא", "שרית", "ליה", "אתי", "לכבויי", "אבל", "הכא", "אי", "לא", "שרית", "ליה", "לא", "אתי", "לאפוקי"]
def paragraph9 : List String := ["או", "דלמא", "אפילו", "למאן", "דאמר", "אין", "מערימין", "בדליקה", "התם", "דרך", "הוצאה", "בכך", "אבל", "הכא", "אין", "דרך", "הוצאה", "בכך", "אימא", "שפיר", "דמי", "תיקו:"]
def paragraph10 : List String := ["מתני׳", "הקיטע", "יוצא", "בקב", "שלו", "דברי", "ר'", "מאיר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def context65ap16 : List String := ["לא", "שביק", "להו", "יוצאות", "בחוטין", "והאנן", "תנן", "הבנות", "יוצאות", "בחוטין", "בנתיה", "דאבוה", "דשמואל", "דצבעונין", "הוו"]
def context65ap17 : List String := ["לא", "שביק", "להו", "גניאן", "גבי", "הדדי", "לימא", "מסייע", "ליה", "לרב", "הונא", "דאמר", "ר\"ה", "נשים", "המסוללות", "זו", "בזו"]
def context65bp6 : List String := ["בעי", "אביי", "אשה", "מהו", "שתערים", "ותפרוף", "על", "האגוז", "להוציא", "לבנה", "קטן", "בשבת"]
def context65bp10 : List String := ["מתני׳", "הקיטע", "יוצא", "בקב", "שלו", "דברי", "ר'", "מאיר"]
def context66ap1 : List String := ["ורבי", "יוסי", "אוסר"]
def precaution (legal concern : Bool) := legal || concern
def approve (fire usual avert unusual : Bool) := (fire && avert) || (!usual && unusual)
def support (countsAsWear : Bool) := countsAsWear
def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((context65ap16.drop 10).take 3 = ["בנתיה", "דאבוה", "דשמואל"]) else
  if p = «rav-huna» then decide ((context65ap17.drop 9).take 2 = ["לרב", "הונא"]) else
  if p = «abaye» then decide ((context65bp6.drop 0).take 8 = ["בעי", "אביי", "אשה", "מהו", "שתערים", "ותפרוף", "על", "האגוז"]) else
  if p = «rabbi-meir» then decide ((context65bp10.drop 5).take 3 = ["דברי", "ר'", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context66ap1.drop 0).take 3 = ["ורבי", "יוסי", "אוסר"]) else
  false

theorem alternativeMotive  :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 2 = ["פסולות", "לכהונה"] ∧
     (words.drop 4).take 4 = ["כי", "היכי", "דלא", "לילפן"]) ∧
    (precaution false true = precaution true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem fastener  :
    (inPassage «abaye» = true ∧
     (words.drop 10).take 3 = ["תיבעי", "למ\"ד", "מערימין"] ∧
     (words.drop 29).take 2 = ["אתי", "לכבויי"] ∧
     (words.drop 54).take 4 = ["אין", "דרך", "הוצאה", "בכך"]) ∧
    (approve true true true false ≠ approve false false true false ∧ approve true true false true ≠ approve false false false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem woodenSupport  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 63).take 4 = ["הקיטע", "יוצא", "בקב", "שלו"]) ∧
    (support true = true ∧ support false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FasteningANutAndGoingOut
