import VerifiedTalmud.Catalog
/-! 66a:5. Model only the evidentiary route in the text. A difference between the two observations precludes attributing one to the other. Rabbi Yehuda HaNasi credits her statement of the source. Assume no other evidence beyond that statement and the stated comparison. -/
namespace Talmud.CredibleReportAndContraryAppearance
open Catalog

def words : List String := ["ואם", "היה", "דם", "מכתה", "משונה", "מדם", "ראייתה", "אינה", "תולה", "ונאמנת", "אשה", "לומר", "מכה", "יש", "לי", "במקור", "שממנה", "דם", "יוצא", "דברי", "רבי"]

abbrev attributionRoute (reported different : Bool) := reported && !different

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 20).take 1 = ["רבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 9 = ["ואם", "היה", "דם", "מכתה", "משונה", "מדם", "ראייתה", "אינה", "תולה"]) ∧
    (attributionRoute r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 12 = ["ונאמנת", "אשה", "לומר", "מכה", "יש", "לי", "במקור", "שממנה", "דם", "יוצא", "דברי", "רבי"]) ∧
    (attributionRoute true d ≠ attributionRoute false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CredibleReportAndContraryAppearance
