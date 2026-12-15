import VerifiedTalmud.Catalog
/-! 14b:7–12. In Shmuel’s creditor case distinguish improvement from produce. This tests the first reply before the challenge from the baraita. Model eligibility of assets for collection, assuming principal can also be collected from free property. -/
namespace Talmud.SeparateReadingsForProduceAndImprovement
open Catalog

def paragraph7 : List String := ["ממשעבדי", "הוא", "דלא", "מפקינן", "הא", "מבני", "חורין", "מפקינן", "וקתני", "מיהא", "לשבח", "קרקעות", "מאי", "לאו", "בלוקח", "מגזלן"]
def paragraph8 : List String := ["לא", "בבעל", "חוב"]
def paragraph9 : List String := ["אי", "בבעל", "חוב", "אימא", "רישא", "אין", "מוציאין", "לאכילת", "פירות", "ואי", "בבעל", "חוב", "בעל", "חוב", "מי", "אית", "ליה", "פירי", "והאמר", "שמואל", "בעל", "חוב", "גובה", "את", "השבח", "שבח", "אין", "אבל", "פירות", "לא"]
def paragraph10 : List String := ["אלא", "פשיטא", "בגוזל", "ונגזל", "ומדרישא", "בגוזל", "ונגזל", "סיפא", "נמי", "בגוזל", "ונגזל"]
def paragraph11 : List String := ["מידי", "אריא", "הא", "כדאיתא", "והא", "כדאיתא"]
def paragraph12 : List String := ["והא", "לא", "תני", "הכי", "לשבח", "קרקעות", "כיצד", "הרי", "שגזל", "שדה", "מחבירו", "והרי", "היא", "יוצאה", "מתחת", "ידו", "כשהוא", "גובה", "גובה", "את", "הקרן", "מנכסים", "משועבדים", "ושבח", "גובה", "מנכסים", "בני", "חורין"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev creditorTakes (produce : Bool) := !produce
abbrev reachable (principal encumbered : Bool) := principal || !encumbered

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 37).take 2 = ["והאמר", "שמואל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 39).take 10 = ["בעל", "חוב", "גובה", "את", "השבח", "שבח", "אין", "אבל", "פירות", "לא"] ∧
     (words.drop 60).take 6 = ["מידי", "אריא", "הא", "כדאיתא", "והא", "כדאיתא"]) ∧
    (creditorTakes p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 84).take 10 = ["גובה", "את", "הקרן", "מנכסים", "משועבדים", "ושבח", "גובה", "מנכסים", "בני", "חורין"]) ∧
    (reachable true e ≠ reachable false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SeparateReadingsForProduceAndImprovement
