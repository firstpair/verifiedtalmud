import VerifiedTalmud.Catalog
/-! Jerusalem Avodah Zarah 1:6:7. The English edition prints
parentheses and proposed emendations in brackets. Compare the selected
tokens using a closed, explicit glossary. The test does not decide which
version an editor ought to adopt. Rav is the transmitter on the sages’ side. -/
namespace Talmud.ComparisonWitnesses
open Catalog

def firstHe : List String := ["חַיָּה", "גַסָּה", "כִבְהֵמָה", "דַקָּה."]
def secondHe : List String := ["חַיָּה", "גַסָּה", "כִבְהֵמָה", "גַסָּה."]

def firstEn : List String := ["(small)", "[large]"]
def secondEn : List String := ["(large)", "[small]"]
def large : String → Option Bool
  | "דַקָּה." | "(small)" | "[small]" => some false
  | "גַסָּה." | "(large)" | "[large]" => some true
  | _ => none
def agrees (p : Person) (n : Nat) :=
  if p = «rabi» then (firstHe[3]?.bind large) = (firstEn[n]?.bind large)
  else if p = «rav» then (secondHe[3]?.bind large) = (secondEn[n]?.bind large)
  else False
theorem common : firstHe.take 3 = secondHe.take 3 ∧ firstHe[3]? ≠ secondHe[3]? := by decide
theorem rabbi : agrees «rabi» 0 ∧ ¬agrees «rabi» 1 := by
  unfold agrees
  simp
  decide
theorem sages : agrees «rav» 0 ∧ ¬agrees «rav» 1 := by
  unfold agrees
  simp [show «rav» ≠ «rabi» by decide]
  decide
theorem switched : firstHe[3]?.bind large = secondEn[1]?.bind large ∧
    secondHe[3]?.bind large = firstEn[1]?.bind large ∧
    firstHe[3]?.bind large ≠ none ∧ secondHe[3]?.bind large ≠ none := by decide

end Talmud.ComparisonWitnesses
