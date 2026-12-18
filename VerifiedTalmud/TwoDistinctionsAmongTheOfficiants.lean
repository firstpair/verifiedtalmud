import VerifiedTalmud.Catalog
/-! 43b:1–2. Within the discussion of Aaron’s descendants, assign zero to appearance alone, one to the human-specific difference and two to a full blemish. Model the restriction as extending upward. Restrict the coding to the three listed classes. The second comparison explains why validity alone cannot distinguish the lower two. -/
namespace Talmud.TwoDistinctionsAmongTheOfficiants
open Catalog

def paragraph1 : List String := ["מאי", "איכא", "בין", "מומא", "לשאינו", "שוה", "בזרעו", "של", "אהרן", "איכא", "משום", "אחולי", "עבודה", "מומא", "מחיל", "עבודה", "דכתיב", "(ויקרא", "כא,", "כג)", "מום", "בו", "ולא", "יחלל", "שאינו", "שוה", "בזרעו", "של", "אהרן", "לא", "מחיל", "עבודה"]
def paragraph2 : List String := ["מאי", "איכא", "בין", "שאינו", "שוה", "בזרעו", "של", "אהרן", "ומשום", "מראית", "העין", "איכא", "בינייהו", "עשה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev profanes1872 (level : Nat) := level = 2
abbrev restricted1872 (level : Nat) := 1 ≤ level

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 6).take 3 = ["בזרעו", "של", "אהרן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 13).take 3 = ["מומא", "מחיל", "עבודה"] ∧
     (words.drop 24).take 8 = ["שאינו", "שוה", "בזרעו", "של", "אהרן", "לא", "מחיל", "עבודה"]) ∧
    ((n ≤ 2 ∧ restricted1872 n ∧ ¬ profanes1872 n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold restricted1872 profanes1872
  omega

theorem consequence (a b : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 40).take 6 = ["ומשום", "מראית", "העין", "איכא", "בינייהו", "עשה:"]) ∧
    ((a ≤ 2 ∧ b ≤ 2) → (((profanes1872 a ↔ profanes1872 b) ∧ (restricted1872 a ↔ restricted1872 b)) ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  unfold profanes1872 restricted1872
  omega

end Talmud.TwoDistinctionsAmongTheOfficiants
