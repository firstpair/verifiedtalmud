import VerifiedTalmud.Catalog
/-! 28b:29. Rabbi Ḥanina; the flag says whether the soul is departing. The departure of the soul is difficult. -/
namespace Talmud.TheSoulsDeparture
open Catalog

def words : List String := ["א\"ר", "חנינא", "קשה", "יציאת", "נשמה", "מן", "הגוף"]

abbrev hard2542 (departure : Bool) : Bool := departure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 2 = ["א\"ר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 2 = ["א\"ר", "חנינא"]) ∧
    (hard2542 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 2).take 5 = ["קשה", "יציאת", "נשמה", "מן", "הגוף"]) ∧
    (hard2542 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSoulsDeparture
