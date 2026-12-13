import VerifiedTalmud.Catalog
/-! 24a:12. In the teaching conveyed to Rava in Rav Amram’s name, weekday and Shabbat differ on the need for a fresh tear exactly on changing garments. For the garment already torn, the tear goes behind on Shabbat. When clothes are changed the requirement of another tear is precisely complementary to that placement. -/
namespace Talmud.AmramAndReplacingTheTornGarment
open Catalog

def words : List String := ["א\"ל", "רבין", "בר", "אדא", "לרבא", "אמר", "תלמידך", "רב", "עמרם", "תניא", "אבל", "כל", "שבעה", "קורעו", "לפניו", "ואם", "בא", "להחליף", "מחליף", "וקורע", "בשבת", "קורעו", "לאחוריו", "ואם", "בא", "להחליף", "מחליף", "ואינו", "קורע"]

def freshTear (sabbath changed : Bool) := changed && !sabbath
def behind (sabbath : Bool) := sabbath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  if p = «rav-amram» then decide ((words.drop 7).take 2 = ["רב", "עמרם"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 15).take 5 = ["ואם", "בא", "להחליף", "מחליף", "וקורע"] ∧
     (words.drop 23).take 6 = ["ואם", "בא", "להחליף", "מחליף", "ואינו", "קורע"]) ∧
    (freshTear false c ≠ freshTear true c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 10).take 5 = ["אבל", "כל", "שבעה", "קורעו", "לפניו"] ∧
     (words.drop 20).take 3 = ["בשבת", "קורעו", "לאחוריו"]) ∧
    (behind s = !freshTear s true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AmramAndReplacingTheTornGarment
