import VerifiedTalmud.Catalog
/-! 11a:5–6, 11a:7, 11a:8, 11a:15. In the proposed comparison with bar Padda and Rabbi Yoḥanan, distinguish an eligible priest, the courtyard and the time limit for the sacred reading. The other report excludes the courtyard. Hold the possibility of explicit sanctification fixed. The views that automatic status attaches in the womb or at birth diverge for offspring that never reached birth. In the alternative explanation use one test for the presence of a fetus when the mother was consecrated. Consider conception before one dedication and after the other. Recover the abbreviated question from the mishna. For the leg of an ordinary animal proposed against a whole sacrifice, the argument needs both extension to the whole and transfer of this rule to substitution. -/
namespace Talmud.TheLivingFetusAndTheLeg
open Catalog

def paragraph5 : List String := ["לימא", "כתנאי", "השוחט", "את", "החטאת", "ומצא", "בה", "בן", "ארבע", "חי", "קתני", "חדא", "אינה", "נאכלת", "אלא", "לזכרי", "כהונה", "ואינה", "נאכלת", "אלא", "לפנים", "מן", "הקלעים", "ואינה", "נאכלת", "אלא", "ליום", "אחד"]
def paragraph6 : List String := ["ותניא", "אידך", "נאכלת", "לכל", "אדם", "ונאכלין", "בכל", "מקום", "ואינן", "נאכלין", "בעזרה", "מאי", "לאו", "תנאי", "היא", "דמר", "סבר", "קדושה", "חלה", "על", "עוברין", "ומר", "סבר", "אין", "קדושה", "חלה", "על", "עוברין"]
def paragraph7 : List String := ["לא", "הני", "תנאי", "בהא", "קא", "מיפלגי", "דמר", "סבר", "ולדות", "קדשים", "בהוייתן", "הן", "קדושים", "ומר", "סבר", "ולדי", "קדשים", "במעי", "אמן", "הן", "קדושים"]
def paragraph8 : List String := ["ואיבעית", "אימא", "חד", "תנא", "הוא", "חדא", "מהלין", "מתנייתא", "במקדיש", "בהמה", "ואח\"כ", "נתעבדה", "וחדא", "מנהון", "שהקדישה", "מעוברת"]
def paragraph15 : List String := ["א\"ר", "יוסי", "והלא", "במוקדשין", "האומר", "רגלה", "של", "זו", "כו'"]
def context10ap12 : List String := ["גמ׳", "אתמר", "בר", "פדא", "אמר", "אין", "קדושה", "חלה", "על", "עוברין", "ורבי", "יוחנן", "אמר", "קדושה", "חלה", "על", "עוברין", "ואזדא", "רבי", "יוחנן", "לטעמיה", "דאמר", "רבי", "יוחנן", "הקדיש", "חטאת", "מעוברת", "וילדה", "רצה", "בה", "מתכפר", "רצה", "בוולדה", "מתכפר"]
def context10ap11 : List String := ["רבי", "יוסי", "אומר", "ממירין", "אברים", "בשלימים", "אבל", "לא", "שלימים", "בהן", "א\"ר", "יוסי", "והלא", "במוקדשין", "האומר", "רגלה", "של", "זו", "עולה", "כולה", "עולה", "אף", "כשיאמר", "רגלה", "של", "זו", "תחת", "זו", "תהא", "כולה", "תמורה", "תחתיה"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph15

def edible (sacred eligible inside timely : Bool) :=
  if sacred then eligible && inside && timely else !inside
def presentAt (conceive dedicate : Nat) := decide (conceive ≤ dedicate)

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((context10ap12.drop 2).take 2 = ["בר", "פדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context10ap12.drop 10).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 93).take 2 = ["א\"ר", "יוסי"]) else
  false

theorem whereEaten (p i t : Bool) :
    (inPassage «bar-padda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["אינה", "נאכלת", "אלא", "לזכרי", "כהונה"] ∧
     (words.drop 36).take 3 = ["ואינן", "נאכלין", "בעזרה"]) ∧
    ((edible true p i t && edible false p i t) = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> cases t <;> decide

theorem atBirth (offspring born : Bool) :
    ((words.drop 66).take 3 = ["בהוייתן", "הן", "קדושים"]) ∧
    ((offspring && born) ≠ offspring ↔ offspring = true ∧ born = false) := by
  refine ⟨by decide, ?_⟩
  cases offspring <;> cases born <;> decide

theorem beforeConception (early c late : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 85).take 4 = ["במקדיש", "בהמה", "ואח\"כ", "נתעבדה"]) ∧
    (early < c → c < late → presentAt c early = false ∧ presentAt c late = true) := by
  refine ⟨by decide, ?_⟩
  simp [presentAt] <;> omega

theorem limbAnalogy (spreads transfer : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context10ap11.drop 14).take 7 = ["האומר", "רגלה", "של", "זו", "עולה", "כולה", "עולה"] ∧
     (words.drop 95).take 6 = ["והלא", "במוקדשין", "האומר", "רגלה", "של", "זו"]) ∧
    ((spreads && transfer) ≠ spreads ↔ spreads = true ∧ transfer = false) := by
  refine ⟨by decide, ?_⟩
  cases spreads <;> cases transfer <;> decide

end Talmud.TheLivingFetusAndTheLeg
