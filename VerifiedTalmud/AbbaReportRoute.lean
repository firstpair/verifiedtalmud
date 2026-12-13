import VerifiedTalmud.Catalog
/-! 19b:9. Read only the two consecutive transmissions. The abbreviated second subject resumes the first hearer. -/
namespace Talmud.AbbaReportRoute
open Catalog

def words : List String := ["אזל", "רבי", "אבא", "אמרה", "קמיה", "דר'", "אלעזר", "אזל", "ר\"א", "אמרה", "קמיה", "דר'", "יוחנן"]

def decode (s : String) : Option Person :=
  if s = "אבא" then some «rabbi-abba» else if s = "אלעזר" ∨ s = "ר\"א" then some «rabbi-elazar-b-pedat» else
  if s = "יוחנן" then some «rabbi-yochanan-b-napacha» else none
def step (a b : Person) :=
  (some a,some b) ∈ [(words[2]?.bind decode,words[6]?.bind decode),(words[8]?.bind decode,words[12]?.bind decode)]
theorem edges (a b : Person) :
    step a b ↔ (a = «rabbi-abba» ∧ b = «rabbi-elazar-b-pedat») ∨ (a = «rabbi-elazar-b-pedat» ∧ b = «rabbi-yochanan-b-napacha») := by
  simp [step,words,decode]
theorem middle (p : Person) : (step «rabbi-abba» p ∧ step p «rabbi-yochanan-b-napacha») ↔ p = «rabbi-elazar-b-pedat» := by
  have h : «rabbi-abba» ≠ «rabbi-elazar-b-pedat» := by decide
  simp [edges,h]; exact fun t => Or.inr t
theorem noShortcut : ¬ step «rabbi-abba» «rabbi-yochanan-b-napacha» := by rw [edges]; decide

end Talmud.AbbaReportRoute
