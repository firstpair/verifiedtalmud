import VerifiedTalmud.Catalog
/-! 56a:7. Between the flight and the report that Rabbi Meir descended from the protagonist, the narrative places conversion. The sequence records the account given here. The report concerning Rabbi Meir follows conversion in the ordered account. It does not identify Rabbi Meir as the person who fled or converted. -/
namespace Talmud.MeirAndTheFlightInGittin
open Catalog

def words : List String := ["א\"ל", "לינוקא", "פסוק", "לי", "פסוקיך", "אמר", "ליה", "(יחזקאל", "כה,", "יד)", "ונתתי", "את", "נקמתי", "באדום", "ביד", "עמי", "ישראל", "וגו'", "אמר", "קודשא", "בריך", "הוא", "בעי", "לחרובי", "ביתיה", "ובעי", "לכפורי", "ידיה", "בההוא", "גברא", "ערק", "ואזל", "ואיגייר", "ונפק", "מיניה", "ר\"מ"]

inductive Event where | fled | converted | descendant deriving DecidableEq
def position : Event → Nat
  | .fled => 0
  | .converted => 1
  | .descendant => 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 35).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (e : Event) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 6 = ["ערק", "ואזל", "ואיגייר", "ונפק", "מיניה", "ר\"מ"]) ∧
    ((position .fled < position e ∧ position e < position .descendant) ↔ e = .converted) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Event) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 32).take 4 = ["ואיגייר", "ונפק", "מיניה", "ר\"מ"]) ∧
    (position .converted < position e ↔ e ≠ .converted ∧ e ≠ .fled) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MeirAndTheFlightInGittin
