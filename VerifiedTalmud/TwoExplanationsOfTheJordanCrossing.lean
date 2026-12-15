import VerifiedTalmud.Catalog
/-! 34b:1–2. The first explanation assigns successive crossing to Rabbi Elazar son of Rabbi Shimon. The other formation is that of the camp. In the second explanation the aligned edition assigns faster water to Rabbi Elazar and faster people to the other view. -/
namespace Talmud.TwoExplanationsOfTheJordanCrossing
open Catalog

def paragraph1 : List String := ["כחנייתן", "עברו", "לדברי", "רבי", "אלעזר", "בר'", "שמעון", "בזה", "אחר", "זה", "עברו"]
def paragraph2 : List String := ["וחד", "אמר", "בין", "מר", "ובין", "מר", "כחנייתן", "עברו", "מר", "סבר", "אדם", "קל", "ומר", "סבר", "מים", "קלים"]

def words : List String := paragraph1 ++ paragraph2
abbrev singleFile (speedAccount elazar : Bool) := !speedAccount && elazar
abbrev waterFaster (elazar : Bool) := elazar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 3).take 4 = ["רבי", "אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 0).take 2 = ["כחנייתן", "עברו"] ∧
     (words.drop 2).take 9 = ["לדברי", "רבי", "אלעזר", "בר'", "שמעון", "בזה", "אחר", "זה", "עברו"]) ∧
    (singleFile s true ≠ singleFile s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 13).take 6 = ["בין", "מר", "ובין", "מר", "כחנייתן", "עברו"] ∧
     (words.drop 19).take 8 = ["מר", "סבר", "אדם", "קל", "ומר", "סבר", "מים", "קלים"]) ∧
    (singleFile true true = singleFile true false ∧ waterFaster true ≠ waterFaster false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoExplanationsOfTheJordanCrossing
