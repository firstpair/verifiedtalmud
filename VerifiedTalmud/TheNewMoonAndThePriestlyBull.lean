import VerifiedTalmud.Catalog
/-! 2b:1, 2b:8–10, 2b:12. Assign the first coordinate to the eater and the second to the food, using opposite purity predicates. Only one of the two arrangements fits the New Moon case. Follow the first account, before the separate view concerning confession. Represent the sent goat, the inner goat and the bull by distinct values. The high priest is in the priestly class. The question about tractate order recalls one edge of the head on each side. For the beard the continuation doubles the lateral count and adds one below. -/
namespace Talmud.TheNewMoonAndThePriestlyBull
open Catalog

def paragraph1 : List String := ["על", "הטהור", "שאכל", "את", "הטמא"]
def paragraph8 : List String := ["ועל", "זדון", "טומאת", "מקדש", "וקדשיו", "שעיר", "הנעשה", "בפנים", "ויום", "הכפורים", "מכפרין"]
def paragraph9 : List String := ["על", "שאר", "עבירות", "שבתורה", "הקלות", "והחמורות", "הזדונות", "והשגגות", "הודע", "ולא", "הודע", "עשה", "ולא", "תעשה", "כריתות", "ומיתות", "בית", "דין", "שעיר", "המשתלח", "מכפר"]
def paragraph10 : List String := ["אחד", "ישראלים", "ואחד", "כהנים", "ואחד", "כהן", "משוח", "מה", "בין", "ישראלים", "לכהנים", "ולכהן", "משוח", "אלא", "שהפר", "מכפר", "על", "הכהנים", "על", "טומאת", "מקדש", "וקדשיו"]
def paragraph12 : List String := ["גמ׳", "מכדי", "תנא", "ממכות", "סליק", "מאי", "שנא", "דתני", "שבועות", "משום", "דתני", "חייב", "על", "הראש", "שתים", "אחת", "מיכן", "ואחת", "מיכן"]
def context2ap8 : List String := ["ועל", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף", "שעירי", "הרגלים", "ושעירי", "ראשי", "חדשים", "מכפרין", "דברי", "ר'", "יהודה", "ר\"ש", "אומר", "שעירי", "הרגלים", "מכפרין", "אבל", "לא", "שעירי", "ראשי", "חדשים", "ועל", "מה", "שעירי", "ראשי", "חדשים", "מכפרין"]
def context2bp11 : List String := ["ר\"ש", "אומר", "כשם", "שדם", "השעיר", "הנעשה", "בפנים", "מכפר", "על", "ישראל", "כך", "דם", "הפר", "מכפר", "על", "הכהנים", "כשם", "שוידויו", "של", "שעיר", "המשתלח", "מכפר", "על", "ישראל", "כך", "וידויו", "של", "פר", "מכפר", "על", "הכהנים:"]
def context3ap1 : List String := ["ועל", "הזקן", "שתים", "מיכן", "ושתים", "מיכן", "ואחת", "מלמטה"]
def words : List String := paragraph1 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph12

def newMoon (eaterPure foodImpure : Bool) := eaterPure && foodImpure
def instrumentFor (priest temple : Bool) := if temple then (if priest then 2 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context2ap8.drop 17).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem requiredAsymmetry (p i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context2ap8.drop 27).take 6 = ["ועל", "מה", "שעירי", "ראשי", "חדשים", "מכפרין"] ∧
     (words.drop 0).take 5 = ["על", "הטהור", "שאכל", "את", "הטמא"]) ∧
    (newMoon p i ≠ newMoon (!p) (!i) ↔ p = i) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem twoDomains (t : Bool) :
    ((context2bp11.drop 10).take 6 = ["כך", "דם", "הפר", "מכפר", "על", "הכהנים"] ∧
     (words.drop 5).take 5 = ["ועל", "זדון", "טומאת", "מקדש", "וקדשיו"] ∧
     (words.drop 16).take 4 = ["על", "שאר", "עבירות", "שבתורה"] ∧
     (words.drop 50).take 5 = ["אלא", "שהפר", "מכפר", "על", "הכהנים"]) ∧
    (instrumentFor false t ≠ instrumentFor true t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem transitionFromMakkot (n : Nat) :
    ((context3ap1.drop 0).take 8 = ["ועל", "הזקן", "שתים", "מיכן", "ושתים", "מיכן", "ואחת", "מלמטה"] ∧
     (words.drop 64).take 4 = ["מאי", "שנא", "דתני", "שבועות"] ∧
     (words.drop 70).take 8 = ["חייב", "על", "הראש", "שתים", "אחת", "מיכן", "ואחת", "מיכן"]) ∧
    ((2*(n+1)+1 : Nat) = (2*n+1)+2 ∧ 2*2+1 = 5 ∧ 2*1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheNewMoonAndThePriestlyBull
