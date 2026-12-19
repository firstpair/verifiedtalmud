import VerifiedTalmud.Catalog
/-! 18a:11–12. Read the first omission as referring to the priest’s absence. The essential operation still requires an agent. Restrict attention to an otherwise acceptable offering. Rabbi Zeira’s suitability distinction allows actual mixing to be omitted if the quantity can be mixed. For positive tenths in one vessel take sixty as the limit. A non-priest poured the oil. -/
namespace Talmud.OmittedPouringAndOmittedMixing
open Catalog

def paragraph11 : List String := ["מתני׳", "לא", "יצק", "לא", "בלל", "ולא", "פתת", "ולא", "מלח", "ולא", "הניף", "לא", "הגיש", "או", "שפתתן", "פתים", "מרובות", "ולא", "משחן", "כשירה:"]
def paragraph12 : List String := ["גמ׳", "מאי", "לא", "יצק", "אילימא", "לא", "יצק", "כלל", "עיכובא", "כתב", "בה", "אלא", "לא", "יצק", "כהן", "אלא", "זר", "אי", "הכי", "לא", "בלל", "נמי", "לא", "בלל", "כהן", "אלא", "זר", "הא", "לא", "בלל", "כלל", "פסולה"]

def words : List String := paragraph11 ++ paragraph12
def context18bp2 : List String := ["ואמר", "ר'", "זירא", "כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו", "וכל", "שאינו", "ראוי", "לבילה", "בילה", "מעכבת", "בו"]
def context18bp1 : List String := ["והתנן", "ששים", "נבללין", "ששים", "וא'", "אין", "נבללין", "והוינן", "בה", "כי", "אינם", "נבללין", "מאי", "הוי", "והתנן", "לא", "בלל", "כשרה"]
def context18bp3 : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא", "לא", "יצק", "לא", "יצק", "כהן", "אלא", "זר", "לא", "בלל", "לא", "בלל", "כלל:"]
inductive Agent where
  | priest | other | nobody
  deriving DecidableEq
def poured (a : Agent) := a != .nobody
def fits (n : Nat) (a : Agent) := 0 < n ∧ n ≤ 60 ∧ poured a = true
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context18bp2.drop 1).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (a : Agent) :
    ((words.drop 1).take 4 = ["לא", "יצק", "לא", "בלל"] ∧
     (words.drop 24).take 13 = ["אילימא", "לא", "יצק", "כלל", "עיכובא", "כתב", "בה", "אלא", "לא", "יצק", "כהן", "אלא", "זר"]) ∧
    ((a ≠ .priest ∧ poured a = true) ↔ a = .other) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 37).take 15 = ["אי", "הכי", "לא", "בלל", "נמי", "לא", "בלל", "כהן", "אלא", "זר", "הא", "לא", "בלל", "כלל", "פסולה"]) ∧
    (((context18bp1.drop 1).take 6 = ["ששים", "נבללין", "ששים", "וא'", "אין", "נבללין"] ∧ (context18bp2.drop 3).take 7 = ["כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו"] ∧ (context18bp3.drop 6).take 12 = ["לא", "יצק", "לא", "יצק", "כהן", "אלא", "זר", "לא", "בלל", "לא", "בלל", "כלל:"]) ∧ (0 < n → (fits n .other ∧ ¬ fits (n+1) .other ↔ n = 60))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  have p : poured .other = true := by decide
  simp [fits,p]
  omega

end Talmud.OmittedPouringAndOmittedMixing
