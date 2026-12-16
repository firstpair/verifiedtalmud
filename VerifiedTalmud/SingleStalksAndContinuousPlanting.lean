import VerifiedTalmud.Catalog
/-! 3:4:4. Model the transferred feature as equality of the two thresholds within a planting context. Their numerical value may still be disputed. Assume a minimum-width rule in natural units. Testing each proposed minimum against the other recovers equality from identical outcomes. -/
namespace Talmud.SingleStalksAndContinuousPlanting
open Catalog

def words : List String := ["עָד", "כְּדוֹן", "בְּרוֹצֵף.", "בְּעוֹשֶׂה", "קְלָחִים", "יְחִידִים.", "כְּמַה", "דְּתֵימַר", "גַּבֵּי", "כֶרֶם", "לֹא", "שַׁנְיָיא", "הוּא", "רוֹצֵף", "הוּא", "עוֹשֶׂה.", "אַף", "הָכָא", "לֹא", "שַׁנְיָא", "הוּא", "רוֹצֵף", "הוּא", "עוֹשֶׂה", "קְלָחִים", "יְחִידִים."]

def threshold1094 (continuous single : Nat) (isolated : Bool) := if isolated then single else continuous

theorem textualCase (n : Nat) (s : Bool) :
    ((words.drop 6).take 20 = ["כְּמַה", "דְּתֵימַר", "גַּבֵּי", "כֶרֶם", "לֹא", "שַׁנְיָיא", "הוּא", "רוֹצֵף", "הוּא", "עוֹשֶׂה.", "אַף", "הָכָא", "לֹא", "שַׁנְיָא", "הוּא", "רוֹצֵף", "הוּא", "עוֹשֶׂה", "קְלָחִים", "יְחִידִים."]) ∧
    (threshold1094 n n s = n) := by
  refine ⟨by decide, ?_⟩
  cases s <;> rfl

theorem consequence (a b : Nat) :
    ((words.drop 16).take 10 = ["אַף", "הָכָא", "לֹא", "שַׁנְיָא", "הוּא", "רוֹצֵף", "הוּא", "עוֹשֶׂה", "קְלָחִים", "יְחִידִים."]) ∧
    ((∀ w : Nat, a ≤ w ↔ b ≤ w) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have ha := h a
    have hb := h b
    omega
  · intro h
    rw [h]
    intro w
    exact Iff.rfl

end Talmud.SingleStalksAndContinuousPlanting
