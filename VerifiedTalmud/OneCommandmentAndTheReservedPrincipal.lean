import VerifiedTalmud.Catalog
/-! 39b:2–3. The negative counterpart includes three denials, of goodness, length of days and inheritance. The second and third have conjunctive prefixes. Distinguish present benefits from a future principal. Holding future reward fixed leaves the availability of present benefits unsettled, the point of the comparison with the listed deeds. -/
namespace Talmud.OneCommandmentAndTheReservedPrincipal
open Catalog

def paragraph2 : List String := ["מתני׳", "כל", "העושה", "מצוה", "אחת", "מטיבין", "לו", "ומאריכין", "לו", "ימיו", "ונוחל", "את", "הארץ", "וכל", "שאינו", "עושה", "מצוה", "אחת", "אין", "מטיבין", "לו", "ואין", "מאריכין", "לו", "ימיו", "ואינו", "נוחל", "את", "הארץ:"]
def paragraph3 : List String := ["גמ׳", "ורמינהי", "אלו", "דברים", "שאדם", "אוכל", "פירותיהן", "בעולם", "הזה", "והקרן", "קיימת", "לו", "לעולם", "הבא", "אלו", "הן", "כבוד", "אב", "ואם", "וגמילות", "חסדים", "והכנסת", "אורחים", "והבאת", "שלום", "בין", "אדם", "לחבירו", "ותלמוד", "תורה", "כנגד", "כולם"]

def words : List String := paragraph2 ++ paragraph3
abbrev fruits146 (present future : Bool) := present && future

theorem textualCase  :
    ((words.drop 1).take 6 = ["כל", "העושה", "מצוה", "אחת", "מטיבין", "לו"] ∧
     (words.drop 13).take 8 = ["וכל", "שאינו", "עושה", "מצוה", "אחת", "אין", "מטיבין", "לו"]) ∧
    ((paragraph2.filter (· == "אין")).length = 1 ∧ (paragraph2.filter (· == "ואין")).length = 1 ∧ (paragraph2.filter (· == "ואינו")).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 33).take 10 = ["שאדם", "אוכל", "פירותיהן", "בעולם", "הזה", "והקרן", "קיימת", "לו", "לעולם", "הבא"]) ∧
    (fruits146 p true = p ∧ fruits146 true true ≠ fruits146 false true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OneCommandmentAndTheReservedPrincipal
