import VerifiedTalmud.Catalog
/-! 62a:1–2. Compare all contents in the first case with the stack alone in Rabbi Yehuda’s concession about borrowed space. Use separate nonoverlapping values. Hold the visible stack fixed and vary the value of the unauthorized concealed articles. -/
namespace Talmud.ConcealmentAndTheLoanOfStackingSpace
open Catalog

def paragraph1 : List String := ["במה", "דברים", "אמורים", "במדליק", "בתוך", "שלו", "והלכה", "ודלקה", "בתוך", "של", "חבירו", "אבל", "מדליק", "בתוך", "של", "חבירו", "(דברי", "הכל)", "משלם", "כל", "מה", "שהיה", "בתוכו"]
def paragraph2 : List String := ["ומודה", "ר'", "יהודה", "לחכמים", "במשאיל", "מקום", "לחבירו", "להגדיש", "גדיש", "והגדיש", "והטמין", "שאין", "משלם", "אלא", "דמי", "גדיש", "בלבד", "להגדיש", "חטין", "והגדיש", "שעורין", "שעורין", "והגדיש", "חטין", "חטין", "וחיפן", "בשעורין", "שעורין", "וחיפן", "בחטים", "שאינו", "משלם", "אלא", "דמי", "שעורין", "בלבד"]

def words : List String := paragraph1 ++ paragraph2
abbrev award75 (allContents : Bool) (stack hidden : Nat) := stack + if allContents then hidden else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 1 = ["יהודה"]) else
  false

theorem textualCase (s h : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 12 = ["אבל", "מדליק", "בתוך", "של", "חבירו", "(דברי", "הכל)", "משלם", "כל", "מה", "שהיה", "בתוכו"] ∧
     (words.drop 23).take 17 = ["ומודה", "ר'", "יהודה", "לחכמים", "במשאיל", "מקום", "לחבירו", "להגדיש", "גדיש", "והגדיש", "והטמין", "שאין", "משלם", "אלא", "דמי", "גדיש", "בלבד"]) ∧
    (award75 true s h - award75 false s h = h) := by
  refine ⟨by decide, ?_⟩
  simp [award75]

theorem consequence (s h k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 6 = ["שאין", "משלם", "אלא", "דמי", "גדיש", "בלבד"]) ∧
    (award75 false s h = award75 false s k ∧ award75 false s h = s) := by
  refine ⟨by decide, ?_⟩
  simp [award75]

end Talmud.ConcealmentAndTheLoanOfStackingSpace
