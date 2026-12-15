import VerifiedTalmud.Catalog
/-! 43b:5–6. The first baraita connects seeing the fringes with the time when blue can be distinguished from white. The second baraita uses adjacent verses on wool and linen and on fringes. Compare only these two derivations. -/
namespace Talmud.TwoKindsOfReminderInTheFringesVerse
open Catalog

def paragraph5 : List String := ["ורבנן", "האי", "(במדבר", "טו,", "לט)", "וראיתם", "אותו", "מאי", "עבדי", "ליה", "מיבעי", "להו", "לכדתניא", "וראיתם", "אותו", "וזכרתם", "ראה", "מצוה", "זו", "וזכור", "מצוה", "אחרת", "התלויה", "בו", "ואיזו", "זו", "זו", "קרית", "שמע", "דתנן", "מאימתי", "קורין", "את", "שמע", "בשחרית", "משיכיר", "בין", "תכלת", "ללבן"]
def paragraph6 : List String := ["ותניא", "אידך", "וראיתם", "אותו", "וזכרתם", "ראה", "מצוה", "זו", "וזכור", "מצוה", "אחרת", "הסמוכה", "לה", "ואיזו", "זו", "זו", "מצות", "כלאים", "דכתיב", "(דברים", "כב,", "יא)", "לא", "תלבש", "שעטנז", "צמר", "ופשתים", "יחדו", "גדילים", "תעשה", "לך"]

def words : List String := paragraph5 ++ paragraph6
inductive Link where | dependence | adjacency deriving DecidableEq
inductive Target where | shema | mixedCloth deriving DecidableEq
abbrev reminder (l : Link) := if l == .dependence then Target.shema else .mixedCloth

theorem textualCase (l : Link) :
    ((words.drop 20).take 4 = ["מצוה", "אחרת", "התלויה", "בו"] ∧
     (words.drop 26).take 3 = ["זו", "קרית", "שמע"] ∧
     (words.drop 35).take 4 = ["משיכיר", "בין", "תכלת", "ללבן"]) ∧
    (reminder l = .shema ↔ l = .dependence) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Link) :
    ((words.drop 48).take 4 = ["מצוה", "אחרת", "הסמוכה", "לה"] ∧
     (words.drop 54).take 3 = ["זו", "מצות", "כלאים"] ∧
     (words.drop 64).take 6 = ["צמר", "ופשתים", "יחדו", "גדילים", "תעשה", "לך"]) ∧
    (reminder a ≠ reminder b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoKindsOfReminderInTheFringesVerse
