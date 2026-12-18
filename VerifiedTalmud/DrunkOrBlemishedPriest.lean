import VerifiedTalmud.Catalog
/-! 14b:1. The flag says whether the priest is unfit. A refutation. -/
namespace Talmud.DrunkOrBlemishedPriest
open Catalog

def words : List String := ["שיכור", "ובעל", "מום", "בקבלה", "בהולכה", "בזריקה", "פסול", "וכן", "יושב", "וכן", "שמאל", "תיובתא"]

abbrev disqualified2647 (unfit : Bool) : Bool := unfit

theorem textualCase  :
    ((words.drop 0).take 7 = ["שיכור", "ובעל", "מום", "בקבלה", "בהולכה", "בזריקה", "פסול"]) ∧
    (disqualified2647 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 1 = ["תיובתא"]) ∧
    (disqualified2647 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DrunkOrBlemishedPriest
