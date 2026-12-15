import VerifiedTalmud.Catalog
/-! 11a:11–12. The first flag marks blood rather than libations, the second the stage after its use on the altar. Blood is lenient at first and stringent at the end. Rabbi Shimon of the mishna is taken as Rabbi Shimon bar Yoḥai. Libations are subject to misuse at first and not once they descend to the drainpipes. -/
namespace Talmud.BloodAndLibationsReversed
open Catalog

def paragraph11 : List String := ["מתני׳", "רבי", "שמעון", "אומר", "הדם", "קל", "בתחלה", "וחמור", "בסופו", "נסכין", "חומר", "בתחלתן", "וקל", "בסופן"]
def paragraph12 : List String := ["דם", "בתחלתו", "אין", "מועלין", "יצא", "לנחל", "קדרון", "מועלין", "בו", "נסכין", "בתחלתן", "מועלין", "בהן", "ירדו", "לשיתין", "אין", "מועלין", "בהן"]

def words : List String := paragraph11 ++ paragraph12
abbrev liableMisuse (isBlood afterUse : Bool) : Bool := if isBlood then afterUse else !afterUse

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 5 = ["הדם", "קל", "בתחלה", "וחמור", "בסופו"]) ∧
    (liableMisuse true false = false ∧ liableMisuse true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 9 = ["נסכין", "בתחלתן", "מועלין", "בהן", "ירדו", "לשיתין", "אין", "מועלין", "בהן"]) ∧
    (liableMisuse false false = true ∧ liableMisuse false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodAndLibationsReversed
