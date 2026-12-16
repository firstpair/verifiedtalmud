import VerifiedTalmud.Catalog
/-! 82a:15. The narrator identifies Pineḥas as the subject and the assembly as the study hall. The inference reads the next act in the verse as subsequent to rising. The chronological observation concerns this incident. The general rule of conduct is the text’s interpretation of that sequence. -/
namespace Talmud.LeavingTheAssemblyInTheNarrative
open Catalog

def words : List String := ["ויקם", "מתוך", "העדה", "ויקח", "רומח", "בידו", "מיכן", "שאין", "נכנסין", "בכלי", "זיין", "לבית", "המדרש", "שלף", "שננה", "והניחה", "באונקלו", "והיה"]

abbrev follows821 (rise nextAct : Nat) := rise < nextAct

def inPassage (p : Person) : Bool :=
  if p = «pinchas» then decide ((words.drop 0).take 3 = ["ויקם", "מתוך", "העדה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «pinchas» = true ∧
     (words.drop 0).take 3 = ["ויקם", "מתוך", "העדה"]) ∧
    (follows821 a b → ¬ follows821 b a ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  unfold follows821
  omega

theorem consequence (t a b : Nat) :
    (inPassage «pinchas» = true ∧
     (words.drop 6).take 3 = ["מיכן", "שאין", "נכנסין"] ∧
     (words.drop 11).take 2 = ["לבית", "המדרש"]) ∧
    (t ≤ a → follows821 a b → t < b) := by
  refine ⟨by decide, ?_⟩
  unfold follows821
  omega

end Talmud.LeavingTheAssemblyInTheNarrative
