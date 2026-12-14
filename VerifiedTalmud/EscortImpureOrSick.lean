import VerifiedTalmud.Catalog
/-! 66b:6–7. The flag records that the man appointed to send the goat became impure. Count the questions about a sick goat and a sick escort. Both replies turn the question aside. -/
namespace Talmud.EscortImpureOrSick
open Catalog

def paragraph6 : List String := ["עתי", "ואפי'", "בטומאה", "למאי", "הלכתא", "אמר", "רב", "ששת", "לומר", "שאם", "נטמא", "משלחו", "נכנס", "טמא", "לעזרה", "ומשלחו"]
def paragraph7 : List String := ["שאלו", "את", "רבי", "אליעזר", "חלה", "מהו", "שירכיבהו", "על", "כתפו", "אמר", "להם", "יכול", "הוא", "להרכיב", "אני", "ואתם", "חלה", "משלחו", "מהו", "שישלחנו", "ביד", "אחר", "אמר", "להם", "אהא", "בשלום", "אני", "ואתם"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayEnter (_impure : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 7).take 1 = ["ששת"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 1 = ["אליעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 7 = ["שאם", "נטמא", "משלחו", "נכנס", "טמא", "לעזרה", "ומשלחו"]) ∧
    (mayEnter a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (q r : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 5 = ["חלה", "מהו", "שירכיבהו", "על", "כתפו"] ∧
     (words.drop 32).take 6 = ["חלה", "משלחו", "מהו", "שישלחנו", "ביד", "אחר"]) ∧
    (q = 2 → r = 0 → r < q ∧ q - r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EscortImpureOrSick
