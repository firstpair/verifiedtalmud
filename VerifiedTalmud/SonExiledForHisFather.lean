import VerifiedTalmud.Catalog
/-! 8b:11. The first flag marks a son who killed his father unintentionally, the second the view of the baraita. On that view he is not exiled. Rav Kahana assigns this view to Rabbi Shimon, taken as Rabbi Shimon bar Yoḥai; Rav Kahana himself is left unnamed by convention. The mishna, following the Rabbis, exiles the son for his father; any other unintentional killer is exiled on both views. -/
namespace Talmud.SonExiledForHisFather
open Catalog

def words : List String := ["והבן", "גולה", "ע\"י", "האב", "כו':", "ורמינהי", "(במדבר", "לה,", "יא)", "מכה", "נפש", "פרט", "למכה", "אביו", "אמר", "רב", "כהנא", "לא", "קשיא", "הא", "ר\"ש", "והא", "רבנן"]

abbrev exiled (killsFather shimonView : Bool) : Bool := !killsFather || !shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 5 = ["מכה", "נפש", "פרט", "למכה", "אביו"]) ∧
    (exiled true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 2 = ["והבן", "גולה"]) ∧
    (exiled true false = true ∧ exiled false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SonExiledForHisFather
