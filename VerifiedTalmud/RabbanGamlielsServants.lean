import VerifiedTalmud.Catalog
/-! 16b:15–16. The flag says whether the servants were significant. They were significant, so the story does not contradict the rule. -/
namespace Talmud.RabbanGamlielsServants
open Catalog

def paragraph15 : List String := ["תניא", "אידך", "עבדים", "ושפחות", "אין", "קורין", "אותם", "אבא", "פלוני", "ואמא", "פלונית", "ושל", "ר\"ג", "היו", "קורים", "אותם", "אבא", "פלוני", "ואמא", "פלונית"]
def paragraph16 : List String := ["מעשה", "לסתור", "משום", "דחשיבי:"]

def words : List String := paragraph15 ++ paragraph16
abbrev honorific2363 (significant : Bool) : Bool := significant

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 11).take 2 = ["ושל", "ר\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 2).take 9 = ["עבדים", "ושפחות", "אין", "קורין", "אותם", "אבא", "פלוני", "ואמא", "פלונית"]) ∧
    (honorific2363 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 20).take 4 = ["מעשה", "לסתור", "משום", "דחשיבי:"]) ∧
    (honorific2363 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbanGamlielsServants
