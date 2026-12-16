import VerifiedTalmud.Catalog
/-! 86b:31. Number the forms from zero. For a nonempty column with signatures below it, the final index is immediately adjacent. Only the formula read with the signatures qualifies when separate texts share a single block of signatures. -/
namespace Talmud.SignaturesBelowSeparateDivorceForms
open Catalog

def words : List String := ["היה", "כותב", "טופס", "לכל", "אחד", "ואחד", "והעדים", "מלמטה", "את", "שהעדים", "ניקרין", "עמו", "כשר:"]

abbrev signed116 (count i : Nat) := i < count ∧ i + 1 = count

theorem textualCase (n : Nat) :
    ((words.drop 0).take 8 = ["היה", "כותב", "טופס", "לכל", "אחד", "ואחד", "והעדים", "מלמטה"]) ∧
    (signed116 (n + 1) n) := by
  refine ⟨by decide, ?_⟩
  unfold signed116
  omega

theorem consequence (n i j : Nat) :
    ((words.drop 8).take 5 = ["את", "שהעדים", "ניקרין", "עמו", "כשר:"]) ∧
    (signed116 n i → signed116 n j → i = j) := by
  refine ⟨by decide, ?_⟩
  unfold signed116
  omega

end Talmud.SignaturesBelowSeparateDivorceForms
