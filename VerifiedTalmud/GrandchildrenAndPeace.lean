import VerifiedTalmud.Catalog
/-! 50a:14. A true flag marks surviving descendants. Rabbi Shmuel bar Naḥmani applies the peace to judges spared from quarrels. Both effects are modeled as following from descendants alone. -/
namespace Talmud.GrandchildrenAndPeace
open Catalog

def words : List String := ["(תהלים", "קכח,", "ו)", "וראה", "בנים", "לבניך", "שלום", "על", "ישראל", "אמר", "רבי", "יהושע", "בן", "לוי", "כיון", "שבנים", "לבניך", "שלום", "על", "ישראל", "דלא", "אתי", "לידי", "חליצה", "ויבום", "רבי", "שמואל", "בר", "נחמני", "אמר", "כיון", "שבנים", "לבניך", "שלום", "על", "דייני", "ישראל", "דלא", "אתי", "לאינצויי:"]

abbrev levirateArises (descendants : Bool) := !descendants
abbrev heirsQuarrel (descendants : Bool) := !descendants

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 11).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 26).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 20).take 5 = ["דלא", "אתי", "לידי", "חליצה", "ויבום"]) ∧
    (levirateArises d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 37).take 3 = ["דלא", "אתי", "לאינצויי:"]) ∧
    ((levirateArises d = false ∧ heirsQuarrel d = false) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GrandchildrenAndPeace
