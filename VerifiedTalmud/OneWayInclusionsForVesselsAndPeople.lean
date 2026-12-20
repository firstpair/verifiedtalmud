import VerifiedTalmud.Catalog
/-! 49b:8–9, 49b:10–11, 49b:15–16, 49b:17–18. Restrict the comparison to the relevant vessels. A measuring vessel can be susceptible to corpse impurity even though serving as a seat is outside its designated use. Compare actual sitting with designation when the measuring vessel must be reclaimed to do its usual work. Isolate the case where actual use would add a vessel to the list. Rav Yehuda’s discussion contrasts the convert and the mamzer by two independent qualifications. Model the two suggested narrow grounds. Neither includes the case missing that particular ground. On the attribution to Rabbi Meir, add the specified visual qualification to otherwise eligible testimony. Compare only that difference in the cited case. -/
namespace Talmud.OneWayInclusionsForVesselsAndPeople
open Catalog

def paragraph8 : List String := ["כל", "המטמא", "מדרס", "וכו'", "כל", "דחזי", "למדרס", "מטמא", "טמא", "מת"]
def paragraph9 : List String := ["ויש", "שמטמא", "טמא", "מת", "ואין", "מטמא", "מדרס", "לאתויי", "מאי", "לאתויי", "סאה", "ותרקב"]
def paragraph10 : List String := ["דתניא", "(ויקרא", "טו,", "ו)", "והיושב", "על", "הכלי", "יכול", "כפה", "סאה", "וישב", "עליה", "או", "תרקב", "וישב", "עליו", "יהא", "טמא"]
def paragraph11 : List String := ["ת\"ל", "(ויקרא", "טו,", "ו)", "אשר", "ישב", "עליו", "הזב", "מי", "שמיוחד", "לישיבה", "יצא", "זה", "שאומרים", "לו", "עמוד", "ונעשה", "מלאכתנו"]
def paragraph15 : List String := ["וצריכי", "דאי", "אשמעינן", "גר", "משום", "דראוי", "לבא", "בקהל", "אבל", "ממזר", "דאין", "ראוי", "לבא", "בקהל", "אימא", "לא"]
def paragraph16 : List String := ["ואי", "אשמעינן", "ממזר", "משום", "דקאתי", "מטפה", "כשרה", "אבל", "גר", "דקאתי", "מטפה", "פסולה", "אימא", "לא", "צריכא"]
def paragraph17 : List String := ["מתני׳", "כל", "הכשר", "לדון", "כשר", "להעיד", "ויש", "שכשר", "להעיד", "ואינו", "כשר", "לדון"]
def paragraph18 : List String := ["גמ׳", "לאתויי", "מאי", "א\"ר", "יוחנן", "לאתויי", "סומא", "באחת", "מעיניו", "ומני"]
def context49bp13 : List String := ["גמ׳", "אמר", "רב", "יהודה", "לאתויי", "ממזר"]
def context49bp14 : List String := ["תנינא", "חדא", "זימנא", "הכל", "כשרין", "לדון", "דיני", "ממונות", "ואין", "הכל", "כשרין", "לדון", "דיני", "נפשות", "והוינן", "בה", "לאתויי", "מאי", "ואמר", "רב", "יהודה", "לאתויי", "ממזר", "חדא", "לאתויי", "גר", "וחדא", "לאתויי", "ממזר"]
def context50ap1 : List String := ["רבי", "מאיר", "היא", "דתניא", "היה", "רבי", "מאיר", "אומר", "מה", "ת\"ל", "(דברים", "כא,", "ה)", "על", "פיהם", "יהיה", "כל", "ריב", "וכל", "נגע", "וכי", "מה", "ענין", "ריבים", "אצל", "נגעים", "מקיש", "ריבים", "לנגעים", "מה", "נגעים", "ביום", "דכתיב", "(ויקרא", "יג,", "יד)", "וביום", "הראות", "בו", "אף", "ריבים", "ביום"]
def context50ap2 : List String := ["ומה", "נגעים", "שלא", "בסומא", "דכתיב", "(ויקרא", "יג,", "יב)", "לכל", "מראה", "עיני", "הכהן", "אף", "ריבים", "שלא", "בסומא", "ומקיש", "נגעים", "לריבים", "מה", "ריבים", "שלא", "בקרובים", "אף", "נגעים", "שלא", "בקרובים"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18

def pressure (vessel designated : Bool) := vessel && designated
def fitToJudge (witness sight : Bool) := witness && sight

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context49bp13.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 105).take 3 = ["יוחנן", "לאתויי", "סומא"]) else
  if p = «rabbi-meir» then decide ((context50ap1.drop 0).take 3 = ["רבי", "מאיר", "היא"]) else
  false

theorem capacity (v s : Bool) :
    ((words.drop 4).take 6 = ["כל", "דחזי", "למדרס", "מטמא", "טמא", "מת"] ∧
     (words.drop 19).take 3 = ["לאתויי", "סאה", "ותרקב"]) ∧
    (pressure v s ≠ v ↔ v = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

theorem improvised (a d : Bool) :
    ((words.drop 29).take 5 = ["יכול", "כפה", "סאה", "וישב", "עליה"] ∧
     (words.drop 55).take 3 = ["עמוד", "ונעשה", "מלאכתנו"]) ∧
    (pressure true a = true ∧ pressure true d = false ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem independent (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context49bp14.drop 23).take 6 = ["חדא", "לאתויי", "גר", "וחדא", "לאתויי", "ממזר"] ∧
     (words.drop 59).take 3 = ["דאי", "אשמעינן", "גר"] ∧
     (words.drop 74).take 3 = ["ואי", "אשמעינן", "ממזר"]) ∧
    ((a || b) = true ∧ (a && b) = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem testimony (w s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context50ap2.drop 12).take 4 = ["אף", "ריבים", "שלא", "בסומא"] ∧
     (words.drop 90).take 5 = ["כל", "הכשר", "לדון", "כשר", "להעיד"] ∧
     (words.drop 106).take 4 = ["לאתויי", "סומא", "באחת", "מעיניו"]) ∧
    (fitToJudge w s ≠ w ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.OneWayInclusionsForVesselsAndPeople
