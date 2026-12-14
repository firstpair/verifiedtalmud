import VerifiedTalmud.Catalog
/-! 38a:2–3. Count one liability for each of the three claimants addressed in the formula. Use three claimants as in the formulas that follow. A general oath counts once. -/
namespace Talmud.DepositOathPerClaimant
open Catalog

def paragraph2 : List String := ["שבועת", "הפקדון", "כיצד", "תן", "לי", "פקדון", "שיש", "לי", "בידך", "כו':", "תנו", "רבנן", "כלל", "אינו", "חייב", "אלא", "אחת", "פרט", "חייב", "על", "כל", "אחת", "ואחת", "דברי", "ר\"מ", "ר'", "יהודה", "אומר", "שבועה", "לא", "לך", "ולא", "לך", "ולא", "לך", "חייב", "על", "כל", "אחת", "ואחת"]
def paragraph3 : List String := ["רבי", "אליעזר", "אומר", "לא", "לך", "ולא", "לך", "ולא", "לך", "שבועה", "חייב", "על", "כל", "אחת", "ואחת", "ר\"ש", "אומר", "עד", "שיאמר", "שבועה", "לכל", "אחת", "ואחת"]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 1 = ["יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 40).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (c l : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 29).take 11 = ["לא", "לך", "ולא", "לך", "ולא", "לך", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (c = 3 → l = c → l = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c g p : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 11 = ["כלל", "אינו", "חייב", "אלא", "אחת", "פרט", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (c = 3 → g = 1 → p = c → p - g = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DepositOathPerClaimant
