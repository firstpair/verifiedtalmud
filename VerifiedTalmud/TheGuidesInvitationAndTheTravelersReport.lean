import VerifiedTalmud.Catalog
/-! 73b:11. Rabba bar bar Hana is identified as the narrator in the preceding paragraph. The first-person report of going and seeing follows the invitation to see the dead of the wilderness. The final words introduce a comparison of appearance. The text uses both a verb of resemblance and an explicit comparison. -/
namespace Talmud.TheGuidesInvitationAndTheTravelersReport
open Catalog

def words : List String := ["אמר", "לי", "תא", "אחוי", "לך", "מתי", "מדבר", "אזלי", "חזיתינהו", "ודמו", "כמאן", "דמיבסמי"]

abbrev report124 := words.drop 7

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 8).take 1 = ["חזיתינהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 0).take 7 = ["אמר", "לי", "תא", "אחוי", "לך", "מתי", "מדבר"] ∧
     (words.drop 7).take 2 = ["אזלי", "חזיתינהו"]) ∧
    (words[5]? = some "מתי" ∧ report124.take 2 = ["אזלי","חזיתינהו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 9).take 3 = ["ודמו", "כמאן", "דמיבסמי"]) ∧
    (report124.drop 2 = ["ודמו","כמאן","דמיבסמי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGuidesInvitationAndTheTravelersReport
