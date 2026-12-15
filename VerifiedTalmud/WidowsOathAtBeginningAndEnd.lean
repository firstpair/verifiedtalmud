import VerifiedTalmud.Catalog
/-! 88b:1–2. One oath, at the end, when she claims her marriage contract. Ḥanan is Ḥanan ben Avishalom of the mishna. Two, at the beginning and at the end. Rabbi Shimon follows Ḥanan; ר"ש in this mishna discussion is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.WidowsOathAtBeginningAndEnd
open Catalog

def paragraph1 : List String := ["אינה", "תובעת", "כתובתה", "אין", "יורשין", "משביעין", "אותה", "וקמיפלגי", "בפלוגתא", "דחנן", "ובני", "כהנים", "גדולים", "דתנן", "מי", "שהלך", "למדינת", "הים", "ואשתו", "תובעת", "מזונות", "חנן", "אומר", "תשבע", "בסוף", "ולא", "תשבע", "בתחלה"]
def paragraph2 : List String := ["נחלקו", "עליו", "בני", "כהנים", "גדולים", "ואמרו", "תשבע", "בתחלה", "ובסוף", "ר\"ש", "כחנן", "רבנן", "כבני", "כהנים", "גדולים"]

def words : List String := paragraph1 ++ paragraph2
abbrev oaths (hanan : Bool) : Nat := if hanan then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «chanan-ben-avshalom» then decide ((words.drop 21).take 2 = ["חנן", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 37).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «chanan-ben-avshalom» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 5 = ["תשבע", "בסוף", "ולא", "תשבע", "בתחלה"]) ∧
    (oaths true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «chanan-ben-avshalom» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 34).take 3 = ["תשבע", "בתחלה", "ובסוף"]) ∧
    (oaths false = 2 ∧ oaths true + 1 = oaths false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowsOathAtBeginningAndEnd
