import VerifiedTalmud.Catalog
/-! 43a:5–6. Restrict the trigger to the two listed discharges and assume the other requirements. A sensation before exit does not itself suffice. Analyze the two stated predicates in the objection only. Their distinction does not decide how broadly the teaching applies. -/
namespace Talmud.ExternalDischargeAndTheTerumaObjection
open Catalog

def paragraph5 : List String := ["אבל", "הזב", "ובעל", "קרי", "אינן", "מטמאין", "וכו'", "זב", "דכתיב", "(ויקרא", "טו,", "ב)", "כי", "יהיה", "זב", "מבשרו", "עד", "שיצא", "זובו", "מבשרו", "בעל", "קרי", "דכתיב", "(ויקרא", "טו,", "טז)", "ואיש", "כי", "תצא", "ממנו", "שכבת", "זרע"]
def paragraph6 : List String := ["היה", "אוכל", "בתרומה", "והרגיש", "וכו'", "אוחז", "והתניא", "ר\"א", "אומר", "כל", "האוחז", "באמה", "ומשתין", "כאילו", "מביא", "מבול", "לעולם"]

def words : List String := paragraph5 ++ paragraph6
abbrev triggered (leftBody : Bool) := leftBody
abbrev citedCase (holding urinating : Bool) := holding && urinating

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 39).take 1 = ["ר\"א"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 2 = ["זב", "דכתיב"] ∧
     (words.drop 16).take 4 = ["עד", "שיצא", "זובו", "מבשרו"] ∧
     (words.drop 26).take 6 = ["ואיש", "כי", "תצא", "ממנו", "שכבת", "זרע"]) ∧
    (triggered false = false ∧ (triggered e = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 6 = ["היה", "אוכל", "בתרומה", "והרגיש", "וכו'", "אוחז"] ∧
     (words.drop 38).take 7 = ["והתניא", "ר\"א", "אומר", "כל", "האוחז", "באמה", "ומשתין"]) ∧
    (citedCase true u = false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ExternalDischargeAndTheTerumaObjection
