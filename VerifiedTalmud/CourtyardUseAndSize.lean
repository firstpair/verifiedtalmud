import VerifiedTalmud.Catalog
/-! 22a:17. Rabbi Shimon ben Elazar includes both five and ten kor for residential use. Any explanation by a bare numerical ceiling would have to allow at least ten to cover both. A residential-use exception changes a pure ceiling test exactly above its ceiling. This model does not assign a legal size limit to the other uses. -/
namespace Talmud.CourtyardUseAndSize
open Catalog

def words : List String := ["כלל", "אמר", "רבי", "שמעון", "בן", "אלעזר", "כל", "אויר", "שתשמישו", "לדירה", "כגון", "דיר", "וסהר", "מוקצה", "וחצר", "אפילו", "בית", "חמשת", "כורים", "ובית", "עשרת", "כורים", "מותר"]

def covered (residential : Bool) (area ceiling : Nat) := residential = true ∨ area ≤ ceiling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 2).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 6).take 4 = ["כל", "אויר", "שתשמישו", "לדירה"] ∧
     (words.drop 15).take 8 = ["אפילו", "בית", "חמשת", "כורים", "ובית", "עשרת", "כורים", "מותר"]) ∧
    ((covered false 5 c ∧ covered false 10 c) ↔ 10 ≤ c) := by
  refine ⟨by decide, ?_⟩
  simp [covered]
  omega

theorem consequence (a c : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 10).take 5 = ["כגון", "דיר", "וסהר", "מוקצה", "וחצר"]) ∧
    ((covered true a c ∧ ¬covered false a c) ↔ c < a) := by
  refine ⟨by decide, ?_⟩
  simp [covered]

end Talmud.CourtyardUseAndSize
