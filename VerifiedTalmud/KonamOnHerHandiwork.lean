import VerifiedTalmud.Catalog
/-! 93a:1–2. The first flag marks Rabbi Akiva’s view, the second that she may earn more than she owes him. For the first tanna the vow is void, so he need not annul it. She may earn more than what is due to him, and the vow would bind the surplus, so on Rabbi Akiva’s view he must annul whenever that is possible. -/
namespace Talmud.KonamOnHerHandiwork
open Catalog

def paragraph1 : List String := ["קונם", "שאני", "עושה", "לפיך", "אין", "צריך", "להפר"]
def paragraph2 : List String := ["ר\"ע", "אומר", "יפר", "שמא", "תעדיף", "עליו", "יותר", "מן", "הראוי", "לו"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustAnnul (akivaView mayExceed : Bool) : Bool := akivaView && mayExceed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 7).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 3 = ["אין", "צריך", "להפר"]) ∧
    (mustAnnul false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 3 = ["שמא", "תעדיף", "עליו"]) ∧
    (mustAnnul true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.KonamOnHerHandiwork
