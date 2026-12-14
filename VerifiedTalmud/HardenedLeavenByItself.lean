import VerifiedTalmud.Catalog
/-! 43a:12. The first flag says the leaven is fully leavened grain; the second that it is in a mixture. Hardened leaven is not full leaven, and Rabbi Meir subjects it to a negative commandment even unmixed. All the more so full grain leaven in a mixture is under the negative commandment, whether or not the grain is fully leavened. -/
namespace Talmud.HardenedLeavenByItself
open Catalog

def words : List String := ["שמעינן", "ליה", "לרבי", "מאיר", "נוקשה", "בעיניה", "בלאו", "וכל", "שכן", "חמץ", "דגן", "גמור", "על", "ידי", "תערובת"]

abbrev flogged (fullGrain mixed : Bool) : Bool := !fullGrain || mixed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["לרבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 3 = ["נוקשה", "בעיניה", "בלאו"]) ∧
    (flogged false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 8 = ["וכל", "שכן", "חמץ", "דגן", "גמור", "על", "ידי", "תערובת"]) ∧
    (flogged f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HardenedLeavenByItself
