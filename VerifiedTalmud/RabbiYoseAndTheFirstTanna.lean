import VerifiedTalmud.Catalog
/-! 19b:12–13. The first flag marks an a fortiori inference (otherwise a verbal analogy), the second one received from one’s teachers. One may draw an a fortiori inference on one’s own, but not a verbal analogy without a tradition. The first flag marks that the first tanna is Rabbi Yose, the second that his view is the same. The repetition teaches that the anonymous first tanna is Rabbi Yose, for whoever reports a statement in its author’s name brings redemption. Rabbi Yose of the Mishnah is Rabbi Yose ben Ḥalafta. -/
namespace Talmud.RabbiYoseAndTheFirstTanna
open Catalog

def paragraph12 : List String := ["ורבנן", "אדם", "דן", "ק\"ו", "מעצמו", "ואין", "אדם", "דן", "ג\"ש", "מעצמו"]
def paragraph13 : List String := ["רבי", "יוסי", "אומר", "לא", "כך", "וכו'", "היינו", "ת\"ק", "הא", "קמ\"ל", "מאן", "ת\"ק", "רבי", "יוסי", "וכל", "האומר", "דבר", "בשם", "אומרו", "מביא", "גאולה", "לעולם"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayDeriveAlone (aFortiori received : Bool) : Bool := aFortiori || received
abbrev redundant (firstIsYose sameView : Bool) : Bool := sameView && !firstIsYose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["ורבנן", "אדם", "דן"]) ∧
    (mayDeriveAlone true r = true ∧ mayDeriveAlone false false = false ∧ mayDeriveAlone false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 8 = ["וכל", "האומר", "דבר", "בשם", "אומרו", "מביא", "גאולה", "לעולם"]) ∧
    (redundant true s = false ∧ redundant false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiYoseAndTheFirstTanna
