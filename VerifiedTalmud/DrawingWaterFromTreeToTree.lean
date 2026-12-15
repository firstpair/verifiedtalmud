import VerifiedTalmud.Catalog
/-! 6b:5. The first flag marks watering the whole field, the second the Sages’ view. For Rabbi Eliezer ben Ya’akov he may draw water from tree to tree provided he does not water the whole field; the Sages permit both. He is left unnamed because the catalog has two identical entries for Rabbi Eliezer ben Ya’akov. The first flag marks seeds that were watered before the Festival, the second the Sages’ view. For the first Tanna only seeds already watered may be watered; the Sages permit this case too. -/
namespace Talmud.DrawingWaterFromTreeToTree
open Catalog

def words : List String := ["מתני׳", "ר\"א", "בן", "יעקב", "אומר", "מושכין", "את", "המים", "מאילן", "לאילן", "ובלבד", "שלא", "ישקה", "את", "כל", "השדה", "זרעים", "שלא", "שתו", "לפני", "המועד", "לא", "ישקם", "במועד", "וחכמים", "מתירין", "בזה", "ובזה:"]

abbrev mayDrawToTree (wholeField sages : Bool) : Bool := sages || !wholeField
abbrev mayWaterSeeds (drankBefore sages : Bool) : Bool := sages || drankBefore

theorem textualCase (w : Bool) :
    ((words.drop 10).take 6 = ["ובלבד", "שלא", "ישקה", "את", "כל", "השדה"]) ∧
    (mayDrawToTree w false = !w ∧ mayDrawToTree w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    ((words.drop 24).take 2 = ["וחכמים", "מתירין"]) ∧
    (mayWaterSeeds d false = d ∧ mayWaterSeeds d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DrawingWaterFromTreeToTree
