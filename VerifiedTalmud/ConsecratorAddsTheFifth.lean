import VerifiedTalmud.Catalog
/-! 10a:3. First flag: he is the consecrator; second: he is the one atoned for. Rava reads “if the one who consecrated shall redeem”: the consecrator, not the one atoned for. A fifth of the total, i.e. a quarter of the value (the standard Talmudic reckoning): on 100 the addition is 25. -/
namespace Talmud.ConsecratorAddsTheFifth
open Catalog

def words : List String := ["בעי", "רמי", "בר", "חמא", "מקדיש", "מוסיף", "חומש", "או", "מכפר", "מוסיף", "חומש", "אמר", "רבא", "אמר", "קרא", "(ויקרא", "כז,", "טו)", "ואם", "המקדיש", "יגאל", "את", "ביתו", "מקדיש", "ולא", "מתכפר"]

abbrev addsFifth (consecrator atoned : Bool) : Bool := consecrator && !atoned
abbrev fifthOf (price : Nat) : Nat := price / 4

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 3 = ["מקדיש", "ולא", "מתכפר"]) ∧
    (addsFifth true false = true ∧ addsFifth false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 5 = ["ואם", "המקדיש", "יגאל", "את", "ביתו"]) ∧
    (fifthOf 100 = 25 ∧ (fifthOf p = 0 → p < 4)) := by
  refine ⟨by decide, ?_⟩
  unfold fifthOf
  omega

end Talmud.ConsecratorAddsTheFifth
