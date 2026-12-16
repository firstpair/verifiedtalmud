import VerifiedTalmud.Catalog
/-! 69b:1. The case begins on 69a with a bird found to be a tereifa after proper melika. The flag means swallowing the requisite olive-bulk. Rabbi Meir holds that melika removes carcass impurity in this case. Rabbi Yehuda retains it. This comparison concerns impurity alone. -/
namespace Talmud.TheTereifaBirdAndThroatImpurity
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "מטמא"]

abbrev throat245 (yehuda swallowed : Bool) := yehuda && swallowed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["רבי", "יהודה", "אומר", "מטמא"]) ∧
    (throat245 true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["רבי", "יהודה", "אומר", "מטמא"]) ∧
    (throat245 true true = true ∧ throat245 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTereifaBirdAndThroatImpurity
