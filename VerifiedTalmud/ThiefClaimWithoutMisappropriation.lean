import VerifiedTalmud.Catalog
/-! 107b:4. Rabbi Ḥiyya bar Yosef rules that a bailee who falsely claims the deposit was stolen is not liable until he has misappropriated it. The first flag is the false claim of theft; the second that he misappropriated the deposit. The verse implies that once he has put his hand to it he is liable; without misappropriation the claim alone does not make him liable. -/
namespace Talmud.ThiefClaimWithoutMisappropriation
open Catalog

def words : List String := ["וא\"ר", "חייא", "בר", "יוסף", "הטוען", "טענת", "גנב", "בפקדון", "אינו", "חייב", "עד", "שישלח", "בו", "יד", "מאי", "טעמא", "(שמות", "כב,", "ז)", "ונקרב", "בעל", "הבית", "אל", "האלהים", "אם", "לא", "שלח", "ידו", "במלאכת", "רעהו", "מכלל", "דאי", "שלח", "בה", "יד", "מיחייב", "למימרא", "דבשלח", "בה", "יד", "עסקינן"]

abbrev liableDouble (claimsTheft misappropriated : Bool) := claimsTheft && misappropriated

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 1).take 3 = ["חייא", "בר", "יוסף"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 4).take 10 = ["הטוען", "טענת", "גנב", "בפקדון", "אינו", "חייב", "עד", "שישלח", "בו", "יד"]) ∧
    (liableDouble true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 30).take 6 = ["מכלל", "דאי", "שלח", "בה", "יד", "מיחייב"]) ∧
    (liableDouble c true = c ∧ liableDouble c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThiefClaimWithoutMisappropriation
