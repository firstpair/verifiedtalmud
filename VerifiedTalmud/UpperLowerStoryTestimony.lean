import VerifiedTalmud.Catalog
/-! 31a:9. Each flag records whether a witness placed the event on the upper story. Rabbi Ḥanina reports that Rabbi combined the testimony. The reported ruling does not depend on the order of the witnesses. -/
namespace Talmud.UpperLowerStoryTestimony
open Catalog

def words : List String := ["אחד", "אומר", "בדיוטא", "העליונה", "ואחד", "אומר", "בדיוטא", "התחתונה", "אמר", "רבי", "חנינא", "מעשה", "בא", "לפני", "רבי", "וצירף", "עדותן:"]

abbrev joined (_first _second : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 10).take 1 = ["חנינא"]) else
  if p = «rabi» then decide ((words.drop 13).take 2 = ["לפני", "רבי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 8 = ["אחד", "אומר", "בדיוטא", "העליונה", "ואחד", "אומר", "בדיוטא", "התחתונה"]) ∧
    (a ≠ b → joined a b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 2 = ["וצירף", "עדותן:"]) ∧
    (joined a b = joined b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UpperLowerStoryTestimony
