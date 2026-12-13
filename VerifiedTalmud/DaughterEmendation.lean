import VerifiedTalmud.Catalog
/-! 27a:3. Rava challenges the initial formulation in two stages. -/
namespace Talmud.DaughterEmendation
open Catalog

def words : List String := ["מיתיבי", "נושא", "אדם", "דומה", "אמר", "רבא", "ותסברא", "נושא", "לכתחלה", "אלא", "אם", "נשא", "תני", "נמי", "בת", "דומה"]

def corrections (p : Person) := if p = «rava» then words.drop 10 else []
theorem conditional : (corrections «rava»).take 2 = ["אם","נשא"] ∧
    words[1]? = some "נושא" := by decide
theorem kinship : (corrections «rava»).drop 4 = "בת" :: (words.drop 3).take 1 := by decide

end Talmud.DaughterEmendation
