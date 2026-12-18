import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 97b:8–9. Seventy years for the first, fifty-two for the second and two and a half for Bar Koziva; counted in half-years, 140, 104 and 5. The flags mark a calculated end that has passed and a Messiah who tarries. Rabbi Shmuel bar Naḥmani, citing Rabbi Yonatan, curses them: though he tarry, wait. -/
namespace Talmud.KingdomsAndTheTarryingEnd
open Catalog

def paragraph8 : List String := ["אלא", "מלכות", "ראשון", "שבעים", "שנה", "מלכות", "שניה", "חמשים", "ושתים", "ומלכות", "בן", "כוזיבא", "שתי", "שנים", "ומחצה"]
def paragraph9 : List String := ["מאי", "ויפח", "לקץ", "ולא", "יכזב", "א\"ר", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "תיפח", "עצמן", "של", "מחשבי", "קיצין", "שהיו", "אומרים", "כיון", "שהגיע", "את", "הקץ", "ולא", "בא", "שוב", "אינו", "בא", "אלא", "חכה", "לו", "שנאמר", "אם", "יתמהמה", "חכה", "לו", "שמא", "תאמר", "אנו", "מחכין", "והוא", "אינו", "מחכה", "ת\"ל", "(ישעיהו", "ל,", "יח)", "לכן", "יחכה", "ה'", "לחננכם", "ולכן", "ירום", "לרחמכם"]

def words : List String := paragraph8 ++ paragraph9
abbrev halfYears (first second barKoziva : Nat) : Nat := 2 * first + 2 * second + barKoziva
abbrev mustWait (endPassed tarries : Bool) := !endPassed || tarries

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 21).take 3 = ["שמואל", "בר", "נחמני"]) else
  false


def participant (p : Person) : Bool :=
  if p = «bar-kokhba» then decide ((paragraph8.drop 10).take 2 = ["בן", "כוזיבא"]) else
  if p = «rabbi-yonatan-reported-by-shmuel-bar-nahmani» then decide ((paragraph9.drop 11).take 2 = ["יונתן", "תיפח"]) else
  if p = «isaiah» then decide ((paragraph9.drop 44).take 3 = ["(ישעיהו", "ל,", "יח)"]) else
  false

theorem textualCase (n : Nat) :
    (participant «bar-kokhba» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 1).take 8 = ["מלכות", "ראשון", "שבעים", "שנה", "מלכות", "שניה", "חמשים", "ושתים"]) ∧
    (halfYears 70 52 5 = 249 ∧ halfYears 0 0 n = n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold halfYears
  omega

theorem consequence (t : Bool) :
    (participant «bar-kokhba» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 47).take 4 = ["אם", "יתמהמה", "חכה", "לו"]) ∧
    (mustWait true true = true ∧ mustWait false t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.KingdomsAndTheTarryingEnd
