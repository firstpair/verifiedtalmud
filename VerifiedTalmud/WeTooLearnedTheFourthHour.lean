import VerifiedTalmud.Catalog
/-! 27a:5. By Rabbi Yehuda’s view (in the English context), the morning prayer runs until the fourth hour; by the Rabbis’ view, until midday. Plain Rav Naḥman is taken as Rav Naḥman bar Yaakov. He cites a mishna supporting the earlier limit for Rabbi Yehuda. -/
namespace Talmud.WeTooLearnedTheFourthHour
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "אף", "אנן", "נמי", "תנינא"]

abbrev morningDeadline (rabbiYehuda : Bool) : Nat := if rabbiYehuda then 4 else 6

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) ∧
    (morningDeadline true = 4 ∧ morningDeadline false = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 4 = ["אף", "אנן", "נמי", "תנינא"]) ∧
    (morningDeadline true < morningDeadline false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeTooLearnedTheFourthHour
