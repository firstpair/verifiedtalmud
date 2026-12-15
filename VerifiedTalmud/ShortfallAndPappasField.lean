import VerifiedTalmud.Catalog
/-! 106a:5–6. The shortfall is a percentage of the field. Reaching one sixth, the buyer deducts. The first flag marks the judges’ appraisal, the second an error of a sixth. There the sale is void; here the buyer only deducts. -/
namespace Talmud.ShortfallAndPappasField
open Catalog

def paragraph5 : List String := ["אמר", "לך", "רב", "הונא", "ולטעמיך", "הגיעו", "קא", "תני", "אלא", "כשום", "הדיינין", "ולא", "כשום", "הדיינין", "כשום", "הדיינין", "לשתות", "ולא", "כשום", "הדיינין", "דאילו", "התם", "בטל", "מקח", "ואילו", "הכא", "הגיעו"]
def paragraph6 : List String := ["רב", "פפא", "זבן", "ארעא", "מההוא", "גברא"]

def words : List String := paragraph5 ++ paragraph6
abbrev deducts (shortfall : Nat) : Bool := decide (shortfall * 6 ≥ 100)
abbrev saleVoid (courtAppraisal sixth : Bool) : Bool := courtAppraisal && sixth

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["אמר", "לך", "רב", "הונא"]) else
  if p = «rav-pappa» then decide ((words.drop 27).take 3 = ["רב", "פפא", "זבן"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 3 = ["הגיעו", "קא", "תני"]) ∧
    (deducts 16 = false ∧ deducts 17 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 8).take 6 = ["אלא", "כשום", "הדיינין", "ולא", "כשום", "הדיינין"]) ∧
    (saleVoid true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShortfallAndPappasField
