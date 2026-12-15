import VerifiedTalmud.Catalog
/-! 15b:1. Read the two words introducing what people called him separately from the three words of the epithet. The aligned explanation supplies Haman as referent. Test for the name as a separate word in the epithet. -/
namespace Talmud.RavPappasReportedEpithet
open Catalog

def words : List String := ["בפרוזבוטי", "אמר", "רב", "פפא", "וקרו", "ליה", "עבדא", "דמזדבן", "בטלמי"]

abbrev report := words.drop 4
abbrev epithet := report.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 5 = ["וקרו", "ליה", "עבדא", "דמזדבן", "בטלמי"]) ∧
    (report.take 2 = ["וקרו","ליה"] ∧ epithet = ["עבדא","דמזדבן","בטלמי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 3 = ["עבדא", "דמזדבן", "בטלמי"]) ∧
    ("המן" ∉ epithet ∧ epithet.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavPappasReportedEpithet
