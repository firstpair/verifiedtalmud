import VerifiedTalmud.Catalog
/-! 119a:4–6. The first flag marks Rabbi Meir’s view, which takes the minority into account; the second an evident majority that is present before us. On Rabbi Meir’s view the majority is never decisive by itself. ר"מ is Rabbi Meir. The Rabbis follow only a majority that is present, such as nine shops or the Sanhedrin; the majority of women who give birth is not present, so even the Rabbis do not rely on it here. -/
namespace Talmud.EvidentMajorityAndTheRivalWife
open Catalog

def paragraph4 : List String := ["לא", "תנשא", "ולא", "תתייבם", "וכו':", "בשלמא", "יבומי", "לא", "דדלמא", "מיעברא", "וקפגעה", "באשת", "אח", "דאורייתא", "אלא", "לא", "תנשא", "אמאי", "הלך", "אחר", "רוב", "נשים", "ורוב", "נשים", "מתעברות", "ויולדות"]
def paragraph5 : List String := ["לימא", "ר\"מ", "היא", "דחייש", "למיעוטא"]
def paragraph6 : List String := ["אפילו", "תימא", "רבנן", "כי", "אזלי", "רבנן", "בתר", "רובא", "רובא", "דאיתיה", "קמן", "כגון", "תשע", "חנויות", "וסנהדרי", "אבל", "רובא", "דליתיה", "קמן", "לא", "אזלי", "רבנן", "בתר", "רובא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev followsMajority (meirView present : Bool) := !meirView && present

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 27).take 2 = ["ר\"מ", "היא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 5 = ["לימא", "ר\"מ", "היא", "דחייש", "למיעוטא"]) ∧
    (followsMajority true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 42).take 4 = ["כגון", "תשע", "חנויות", "וסנהדרי"]) ∧
    (followsMajority false true = true ∧ followsMajority false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvidentMajorityAndTheRivalWife
