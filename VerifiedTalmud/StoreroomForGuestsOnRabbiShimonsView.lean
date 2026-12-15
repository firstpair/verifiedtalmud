import VerifiedTalmud.Catalog
/-! 127a:1. The first flag is Rabbi Shimon’s view, the second that the clearing would finish the store. One may not finish it, lest he come to level the holes in the floor. Rabbi Shimon, who does not recognize muktze, so on his view one may move baskets as long as he does not finish the store. ר״ש is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.StoreroomForGuestsOnRabbiShimonsView
open Catalog

def words : List String := ["כדאמרי", "אינשי", "ואי", "בעי", "אפילו", "טובא", "נמי", "מפנין", "ומאי", "אבל", "לא", "את", "האוצר", "שלא", "יגמור", "כולו", "דילמא", "אתי", "לאשוויי", "גומות", "אבל", "אתחולי", "מתחיל", "ומני", "ר\"ש", "היא", "דלית", "ליה", "מוקצה"]

abbrev mayMove (shimonView finishesStore : Bool) : Bool := shimonView && !finishesStore

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 7 = ["אבל", "לא", "את", "האוצר", "שלא", "יגמור", "כולו"]) ∧
    (mayMove s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 6 = ["ומני", "ר\"ש", "היא", "דלית", "ליה", "מוקצה"]) ∧
    (mayMove true false = true ∧ mayMove false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.StoreroomForGuestsOnRabbiShimonsView
