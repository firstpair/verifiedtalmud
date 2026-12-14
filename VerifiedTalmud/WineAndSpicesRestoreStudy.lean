import VerifiedTalmud.Catalog
/-! 13b:4. The first flag marks one accustomed to wine and the second to spices. The baraita names the two together. Rava said that wine and spices made him wise; without either the claim fails. -/
namespace Talmud.WineAndSpicesRestoreStudy
open Catalog

def words : List String := ["והרגיל", "ביין", "ובשמים:", "מסייע", "ליה", "לרבא", "דאמר", "רבא", "חמרא", "וריחני", "פקחין:"]

abbrev restoresStudy (wine spices : Bool) := wine && spices

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["והרגיל", "ביין", "ובשמים:"]) ∧
    (restoresStudy w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["חמרא", "וריחני", "פקחין:"]) ∧
    (restoresStudy w false = false ∧ restoresStudy false s = false ∧ restoresStudy true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.WineAndSpicesRestoreStudy
