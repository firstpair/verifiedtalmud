import VerifiedTalmud.Catalog
/-! 51b:17–19. The cited words list four ordinances: the one just mentioned (“this is one of them”), the gentile’s burnt offering, the convert’s offerings and the High Priest’s meal offering; three remain, as the English also says. ר"ש of the Shekalim mishna is taken as Rabbi Shimon bar Yochai by the project’s convention. The flags mark that the High Priest died and that a successor was appointed. The court’s stipulation covers the interval after his death and before a successor is appointed. -/
namespace Talmud.SevenOrdinancesOfTheCourt
open Catalog

def paragraph17 : List String := ["והתנן", "אר\"ש", "שבעה", "דברים", "התקינו", "ב\"ד", "וזה", "אחד", "מהן", "עובד", "כוכבים", "ששלח", "עולתו", "ממדינת", "הים", "שלח", "עמה", "נסכים", "קריבה", "משלו", "ואם", "לאו", "קריבין", "משל", "ציבור"]
def paragraph18 : List String := ["וכן", "גר", "שמת", "והניח", "זבחים", "יש", "לו", "נסכים", "קריבין", "משלו", "ואם", "לאו", "קריבין", "משל", "ציבור"]
def paragraph19 : List String := ["ותנאי", "ב\"ד", "הוא", "כ\"ג", "שמת", "ולא", "מינו", "כהן", "אחר", "תחתיו", "שתהא", "מנחתו", "קריבה", "משל", "ציבור"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev unlisted (total listed : Nat) : Nat := total - listed
abbrev fromPublic (priestDied successorAppointed : Bool) : Bool := priestDied && !successorAppointed

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 3 = ["אר\"ש", "שבעה", "דברים"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 7 = ["שבעה", "דברים", "התקינו", "ב\"ד", "וזה", "אחד", "מהן"]) ∧
    (unlisted 7 n = 3 ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold unlisted
  omega

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 12 = ["כ\"ג", "שמת", "ולא", "מינו", "כהן", "אחר", "תחתיו", "שתהא", "מנחתו", "קריבה", "משל", "ציבור"]) ∧
    (fromPublic true false = true ∧ fromPublic d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SevenOrdinancesOfTheCourt
