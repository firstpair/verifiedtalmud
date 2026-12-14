import VerifiedTalmud.Catalog
/-! 126a:7. The first flag marks the dog’s mouth lying inside the house and the second his view. On his view the house is impure either way. He is left unnamed: the catalog has two Rabbi Yehuda ben Beteiras and the passage does not settle which. Without his view, the house is impure only when the mouth lies inside. -/
namespace Talmud.DogOnTheThreshold
open Catalog

def words : List String := ["רבי", "יהודה", "בן", "בתירא", "אומר", "בין", "כך", "ובין", "כך", "הבית", "טמא"]

abbrev houseImpure (mouthInside betheiraView : Bool) := mouthInside || betheiraView

theorem textualCase (m : Bool) :
    ((words.drop 5).take 6 = ["בין", "כך", "ובין", "כך", "הבית", "טמא"]) ∧
    (houseImpure m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 0).take 5 = ["רבי", "יהודה", "בן", "בתירא", "אומר"]) ∧
    (houseImpure m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DogOnTheThreshold
