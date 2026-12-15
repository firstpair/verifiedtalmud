import VerifiedTalmud.Catalog
/-! 23b:16. The donor pledges his assessed monetary worth. The baraita directs the court to use the appraisal of a slave as its intermediate comparison. The comparison of slaves to land supplies the assessment criteria. The path records the reasoning and assigns no monetary value. -/
namespace Talmud.AbbahuOnPersonalAssessmentAndLand
open Catalog

def words : List String := ["אמר", "רבי", "אבהו", "באומר", "דמי", "עלי", "דתניא", "האומר", "דמי", "עלי", "שמין", "אותו", "כעבד", "ועבד", "איתקש", "לקרקעות", "דכתיב", "(ויקרא", "כה,", "מו)", "והתנחלתם", "אותם", "לבניכם", "אחריכם", "לרשת", "אחוזה:"]

abbrev assessmentPath := ["personal pledge","slave appraisal","land criteria"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 6 = ["אמר", "רבי", "אבהו", "באומר", "דמי", "עלי"] ∧
     (words.drop 10).take 3 = ["שמין", "אותו", "כעבד"]) ∧
    (assessmentPath.take 2 = ["personal pledge","slave appraisal"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 13).take 3 = ["ועבד", "איתקש", "לקרקעות"]) ∧
    (assessmentPath.getLast? = some "land criteria" ∧ assessmentPath.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbahuOnPersonalAssessmentAndLand
