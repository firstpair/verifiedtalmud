import VerifiedTalmud.Catalog
/-! 49b:1. Use eighths as units. Under the reading of the plural in the reply, two individually insufficient contributions reach the threshold exactly when each contributes one eighth. Compare the quarter for tent impurity to the half-log for the nazirite’s shaving in the next mishna. This is a comparison of volumes only and does not infer a rule about pooling for shaving. -/
namespace Talmud.TentImpurityAndTheShavingThreshold
open Catalog

def words : List String := ["על", "כל", "לאפוקי", "רחוקים", "מת", "לאפוקי", "קרובים", "נפשות", "לאפוקי", "רביעית", "דם", "שיצא", "משני", "מתים", "שמטמא", "באהל", "שנאמר", "על", "כל", "נפשות", "מת", "לא", "יבא:"]
def context49bp2 : List String := ["מתני׳", "על", "אלו", "טומאות", "הנזיר", "מגלח", "על", "המת", "ועל", "כזית", "מן", "המת", "ועל", "כזית", "נצל", "ועל", "מלא", "תרווד", "רקב", "על", "השדרה", "ועל", "הגולגולת", "ועל", "אבר", "מן", "המת", "ועל", "אבר", "מן", "החי", "שיש", "עליו", "בשר", "כראוי", "ועל", "חצי", "קב", "עצמות", "ועל", "חצי", "לוג", "דם"]
def context49bp3 : List String := ["ועל", "מגען", "ועל", "משאן", "ועל", "אהילן", "ועל", "עצם", "כשעורה", "על", "מגעו", "ועל", "משאו"]
def context49ap4 : List String := ["(ויקרא", "כא,", "יא)", "ועל", "כל", "נפשות", "מת", "לא", "יבא", "למה", "לי"]


def tent (eighths : Nat) := 2 ≤ eighths
def shave (eighths : Nat) := 4 ≤ eighths

theorem pooled (a b : Nat) :
    ((context49ap4.drop 3).take 8 = ["ועל", "כל", "נפשות", "מת", "לא", "יבא", "למה", "לי"] ∧
     (words.drop 7).take 9 = ["נפשות", "לאפוקי", "רביעית", "דם", "שיצא", "משני", "מתים", "שמטמא", "באהל"]) ∧
    (¬tent a → ¬tent b → (tent (a+b) ↔ a = 1 ∧ b = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold tent
  omega

theorem distinct (v : Nat) :
    ((context49bp2.drop 39).take 4 = ["ועל", "חצי", "לוג", "דם"] ∧
     (context49bp3.drop 0).take 6 = ["ועל", "מגען", "ועל", "משאן", "ועל", "אהילן"] ∧
     (words.drop 9).take 5 = ["רביעית", "דם", "שיצא", "משני", "מתים"] ∧
     (words.drop 17).take 6 = ["על", "כל", "נפשות", "מת", "לא", "יבא:"]) ∧
    (tent v ∧ ¬shave v ↔ v = 2 ∨ v = 3) := by
  refine ⟨by decide, ?_⟩
  unfold tent shave
  omega

end Talmud.TentImpurityAndTheShavingThreshold
