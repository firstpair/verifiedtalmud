import VerifiedTalmud.Catalog
/-! 97a:21. On 97b he asks about counting a derivative independently alongside its primary category. Both acts are assumed here. Grouping carrying out and carrying in removes one count. This is the contrast under discussion, without attributing a ruling to the questioner. -/
namespace Talmud.RavHanasCountingQuestion
open Catalog

def words : List String := ["יתיב", "רב", "חנא", "וקא", "קשיא", "ליה"]

abbrev count194 (separate : Bool) := if separate then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-chana» then decide ((words.drop 1).take 2 = ["רב", "חנא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chana» = true ∧
     (words.drop 0).take 6 = ["יתיב", "רב", "חנא", "וקא", "קשיא", "ליה"]) ∧
    (count194 s = 2 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-chana» = true ∧
     (words.drop 0).take 6 = ["יתיב", "רב", "חנא", "וקא", "קשיא", "ליה"]) ∧
    (count194 true = count194 false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavHanasCountingQuestion
