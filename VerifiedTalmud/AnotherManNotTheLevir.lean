import VerifiedTalmud.Catalog
/-! 13b:15–16. The flag records Rav Sheisha’s suggestion that the other man is the levir. Rav Ashi, whose reply follows, appears only in abbreviation. Count the point that a levir is not called another and the comparison of death to divorce. -/
namespace Talmud.AnotherManNotTheLevir
open Catalog

def paragraph15 : List String := ["אלא", "מדאמר", "קרא", "(דברים", "כ,", "ז)", "פן", "ימות", "במלחמה", "ואיש", "אחר", "יקחנה", "מתקיף", "לה", "רב", "שישא", "בריה", "דרב", "אידי", "אימא", "מאן", "אחר", "יבם"]
def paragraph16 : List String := ["א\"ר", "אשי", "ב'", "תשובות", "בדבר", "חדא", "דיבם", "לא", "איקרי", "אחר", "ועוד", "כתיב", "(דברים", "כד,", "ג)", "ושנאה", "האיש", "האחרון", "וכתב", "לה", "ספר", "כריתות", "או", "כי", "ימות", "האיש", "האחרון", "ואיתקש", "מיתה", "לגירושין", "מה", "גירושין", "שריא", "וגומרת", "אף", "מיתה", "שריא", "וגומרת:"]

def words : List String := paragraph15 ++ paragraph16
abbrev provesRelease (otherMayBeLevir : Bool) := !otherMayBeLevir

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 14).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 19).take 4 = ["אימא", "מאן", "אחר", "יבם"]) ∧
    (provesRelease l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 29).take 4 = ["דיבם", "לא", "איקרי", "אחר"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AnotherManNotTheLevir
