import VerifiedTalmud.Catalog
/-! 101a:1–3. Shmuel at 100b:25–27 gives refusal no delay. Compare the earliest permitted month after each exit using the same starting month. Hold the independent kinship restriction fixed. The added waiting rule changes the combined answer at that boundary only for an otherwise permitted match. -/
namespace Talmud.WaitingBeyondTheKinshipRules
open Catalog

def paragraph1 : List String := ["יוצאה", "בגט", "צריכה", "להמתין", "שלשה", "חדשים"]
def paragraph2 : List String := ["מאי", "קמ\"ל", "תנינא", "כולהו", "הממאנת", "באיש", "הוא", "מותר", "בקרובותיה", "והיא", "מותרת", "בקרוביו", "ולא", "פסלה", "מן", "הכהונה", "נתן", "לה", "גט", "הוא", "אסור", "בקרובותיה", "והיא", "אסורה", "בקרוביו", "ופסלה", "מן", "הכהונה"]
def paragraph3 : List String := ["צריכה", "להמתין", "ג'", "חדשים", "איצטריכא", "ליה", "דלא", "תנן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context100bp25 : List String := ["ואזדא", "שמואל", "לטעמיה", "דאמר", "שמואל", "ממאנת", "אין", "לה", "כתובה", "יוצאה", "בגט", "יש", "לה", "כתובה"]
abbrev eligible2004 (start elapsed delay : Nat) := start + delay ≤ elapsed
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context100bp25.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (s t : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["יוצאה", "בגט", "צריכה", "להמתין", "שלשה", "חדשים"]) ∧
    ((eligible2004 s t 0 ∧ ¬ eligible2004 s t 3) ↔ s ≤ t ∧ t ≤ s + 2) := by
  refine ⟨by decide, ?_⟩
  unfold eligible2004
  omega

theorem consequence (s k : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 6 = ["נתן", "לה", "גט", "הוא", "אסור", "בקרובותיה"] ∧
     (words.drop 34).take 8 = ["צריכה", "להמתין", "ג'", "חדשים", "איצטריכא", "ליה", "דלא", "תנן"]) ∧
    (((¬ eligible2004 s (s+2) 3 ∨ k ≠ 0) ∧ eligible2004 s (s+3) 3 ∧ k = 0) ↔ k = 0) := by
  refine ⟨by decide, ?_⟩
  unfold eligible2004
  omega

end Talmud.WaitingBeyondTheKinshipRules
