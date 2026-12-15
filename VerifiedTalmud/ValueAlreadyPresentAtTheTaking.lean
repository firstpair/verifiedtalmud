import VerifiedTalmud.Catalog
/-! 93b:1–3. Decompose the initial valuation into a base and a premium for a condition already present at the taking. Measure amounts in whole units and compare with the initial valuation holding initial condition fixed. -/
namespace Talmud.ValueAlreadyPresentAtTheTaking
open Catalog

def paragraph1 : List String := ["מתני׳", "הגוזל", "עצים", "ועשאן", "כלים", "צמר", "ועשאן", "בגדים", "משלם", "כשעת", "הגזלה"]
def paragraph2 : List String := ["גזל", "פרה", "מעוברת", "וילדה", "רחל", "טעונה", "וגזזה", "משלם", "דמי", "פרה", "העומדת", "לילד", "ודמי", "רחל", "העומדת", "ליגזז"]
def paragraph3 : List String := ["גזל", "פרה", "ונתעברה", "אצלו", "וילדה", "רחל", "ונטענה", "אצלו", "וגזזה", "משלם", "כשעת", "הגזלה", "זה", "הכלל", "כל", "הגזלנים", "משלמין", "כשעת", "הגזלה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev due (base increase : Nat) (present : Bool) := if present then base + increase else base

theorem textualCase (b p : Nat) :
    ((words.drop 11).take 7 = ["גזל", "פרה", "מעוברת", "וילדה", "רחל", "טעונה", "וגזזה"] ∧
     (words.drop 27).take 5 = ["גזל", "פרה", "ונתעברה", "אצלו", "וילדה"]) ∧
    (due b p true - due b p false = p) := by
  refine ⟨by decide, ?_⟩
  unfold due
  simp

theorem consequence (b p later : Nat) (initial : Bool) :
    ((words.drop 36).take 10 = ["משלם", "כשעת", "הגזלה", "זה", "הכלל", "כל", "הגזלנים", "משלמין", "כשעת", "הגזלה:"]) ∧
    (due b p initial < due b p initial + later ↔ 0 < later) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ValueAlreadyPresentAtTheTaking
