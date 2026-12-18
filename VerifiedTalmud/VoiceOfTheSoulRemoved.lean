import VerifiedTalmud.Catalog
/-! 21a:1. The flag says whether the Sages prayed. It was eliminated. -/
namespace Talmud.VoiceOfTheSoulRemoved
open Catalog

def words : List String := ["ויש", "אומרים", "אף", "רידייא", "ובעו", "רבנן", "רחמי", "אנשמה", "בשעה", "שיוצאה", "מן", "הגוף", "ובטלוה"]

abbrev heard3122 (prayed : Bool) : Bool := !prayed

theorem textualCase  :
    ((words.drop 0).take 4 = ["ויש", "אומרים", "אף", "רידייא"]) ∧
    (heard3122 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 9 = ["ובעו", "רבנן", "רחמי", "אנשמה", "בשעה", "שיוצאה", "מן", "הגוף", "ובטלוה"]) ∧
    (heard3122 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VoiceOfTheSoulRemoved
