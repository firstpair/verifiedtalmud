import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111a:9. The tanna who permits rose oil for the loins is Rabbi Shimon bar Yoḥai. Rav Shimi bar Ḥiyya reports another ruling in the name of the same master, which seems to go against Rabbi Shimon. -/
namespace Talmud.RoseOilForTheLoins
open Catalog

def words : List String := ["החושש", "במתניו", "כו':", "אמר", "ר'", "אבא", "בר", "זבדא", "אמר", "רב", "הלכה", "כר'", "שמעון", "למימרא", "דרב", "כר'", "שמעון", "סבירא", "ליה", "והאמר", "רב", "שימי", "בר", "חייא", "משמיה", "דרב", "האי", "מסוכרייא", "דנזייתא"]

abbrev rulesWith (reporter : Person) : Option Person := if reporter = «rebbi-abba-b-zavida» then some «shimon-bar-yochai» else none
abbrev reportsInNameOf (p : Person) : Option Person := if p = «rav-shimi-b-hiyya» ∨ p = «rebbi-abba-b-zavida» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 5).take 3 = ["אבא", "בר", "זבדא"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["אמר", "רב"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 1 = ["שמעון"]) else
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 21).take 3 = ["שימי", "בר", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 5).take 6 = ["אבא", "בר", "זבדא", "אמר", "רב", "הלכה"]) ∧
    (rulesWith «rebbi-abba-b-zavida» = some «shimon-bar-yochai» ∧ reportsInNameOf «rebbi-abba-b-zavida» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 19).take 7 = ["והאמר", "רב", "שימי", "בר", "חייא", "משמיה", "דרב"]) ∧
    (reportsInNameOf «rav-shimi-b-hiyya» = some «rav» ∧ reportsInNameOf «rav-shimi-b-hiyya» = reportsInNameOf «rebbi-abba-b-zavida») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoseOilForTheLoins
