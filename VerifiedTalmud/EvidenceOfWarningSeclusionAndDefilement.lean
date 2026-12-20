import VerifiedTalmud.Catalog
/-! 2b:5–6, 2b:7–9, 2b:20–21. Adopt the proposed comparison with monetary testimony as a default. Requiring two again adds no case, while lowering the count to one changes exactly a singleton. Test the suggested exception during the argument. The circumstance of noncoercion remains an independent condition under either reading. This does not resolve the later textual question. In Rabbi Yosei son of Rabbi Yehuda’s report of Rabbi Eliezer, use the warning rule for the one-witness case while the seclusion comparison fixes duration. Meeting that duration cannot replace a second witness to seclusion. -/
namespace Talmud.EvidenceOfWarningSeclusionAndDefilement
open Catalog

def paragraph5 : List String := ["אין", "נאמן", "בה", "ואלא", "מאי", "בעי"]
def paragraph6 : List String := ["עד", "דאיכא", "תרי", "לישתוק", "קרא", "מיניה", "דאתיא", "דבר", "דבר", "מממון", "ואנא", "ידענא", "מידי", "דהוה", "אכל", "עדיות", "שבתורה"]
def paragraph7 : List String := ["איצטריך", "סד\"א", "סוטה", "שאני", "דרגלים", "לדבר", "שהרי", "קינא", "לה", "ונסתרה", "ליתהימן", "בה", "עד", "אחד"]
def paragraph8 : List String := ["ומי", "מצית", "אמרת", "דאין", "נאמן", "בה", "ושריא", "והא", "מדכתיב", "והיא", "לא", "נתפשה", "מכלל", "דאסורה"]
def paragraph9 : List String := ["איצטריך", "סד\"א", "אין", "נאמן", "בה", "עד", "דאיכא", "תרי", "ובתרי", "נמי", "היא", "דלא", "נתפשה", "קמ\"ל"]
def paragraph20 : List String := ["ואימא", "בה", "ולא", "בקינוי", "קינוי", "איתקש", "לטומאה", "דכתיב", "וקנא", "את", "אשתו", "והיא", "נטמאה"]
def paragraph21 : List String := ["סתירה", "נמי", "איתקש", "לטומאה", "דכתיב", "ונסתרה", "והיא", "נטמאה", "ההוא", "לכמה", "שיעור", "סתירה", "כדי", "טומאה", "הוא", "דאתא"]
def context2bp18 : List String := ["מתני'", "דלא", "כי", "האי", "תנא", "דתניא", "רבי", "יוסי", "ברבי", "יהודה", "אומר", "משום", "ר'", "אליעזר", "המקנא", "לאשתו", "מקנא", "ע\"פ", "עד", "אחד", "או", "ע\"פ", "עצמו", "ומשקה", "לה", "על", "פי", "שנים", "השיבו", "חכמים", "לדברי", "רבי", "יוסי", "ברבי", "יהודה", "אין", "לדבר", "סוף"]
def context2bp4 : List String := ["איצטריך", "סד\"א", "עד", "אין", "בה", "אין", "נאמן", "בה"]
def context2bp19 : List String := ["מ\"ט", "דר'", "יוסי", "ברבי", "יהודה", "אמר", "קרא", "בה", "ולא", "בסתירה"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph20 ++ paragraph21

def enough (limit number : Nat) := decide (limit ≤ number)
def seclusion (witnesses duration minimum : Nat) := enough 2 witnesses && enough minimum duration

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((context2bp18.drop 6).take 4 = ["רבי", "יוסי", "ברבי", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context2bp18.drop 11).take 3 = ["משום", "ר'", "אליעזר"]) else
  false

theorem ordinaryDefault (n : Nat) :
    ((context2bp4.drop 2).take 6 = ["עד", "אין", "בה", "אין", "נאמן", "בה"] ∧
     (words.drop 0).take 3 = ["אין", "נאמן", "בה"] ∧
     (words.drop 6).take 6 = ["עד", "דאיכא", "תרי", "לישתוק", "קרא", "מיניה"]) ∧
    (enough 2 n ≠ enough 1 n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [enough] <;> omega

theorem alternativeReading (support free : Bool) :
    ((context2bp4.drop 2).take 6 = ["עד", "אין", "בה", "אין", "נאמן", "בה"] ∧
     (words.drop 25).take 4 = ["סוטה", "שאני", "דרגלים", "לדבר"] ∧
     (words.drop 46).take 3 = ["והיא", "לא", "נתפשה"] ∧
     (words.drop 59).take 6 = ["ובתרי", "נמי", "היא", "דלא", "נתפשה", "קמ\"ל"]) ∧
    ((support && free) ≠ false ↔ support = true ∧ free = true) := by
  refine ⟨by decide, ?_⟩
  cases support <;> cases free <;> decide

theorem twoAxes (m t : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context2bp19.drop 7).take 3 = ["בה", "ולא", "בסתירה"] ∧
     (words.drop 69).take 3 = ["קינוי", "איתקש", "לטומאה"] ∧
     (words.drop 86).take 8 = ["ההוא", "לכמה", "שיעור", "סתירה", "כדי", "טומאה", "הוא", "דאתא"]) ∧
    (m ≤ t → enough 1 1 = true ∧ seclusion 1 t m = false ∧ seclusion 2 t m = true) := by
  refine ⟨by decide, ?_⟩
  simp [seclusion, enough]

end Talmud.EvidenceOfWarningSeclusionAndDefilement
