import VerifiedTalmud.Catalog
/-! 113a:7. The first flag marks the other city, which Rav Ḥisda identifies as Jericho. The second marks trees still attached to the ground. Compare an attached tree with a detached one in the same city. The model covers only the two cities of this teaching. -/
namespace Talmud.JerichoTreesException
open Catalog

def words : List String := ["ת\"ר", "היו", "בה", "אילנות", "תלושין", "אסורין", "מחוברין", "מותרין", "של", "עיר", "אחרת", "בין", "תלושין", "בין", "מחוברין", "אסור", "מאי", "עיר", "אחרת", "אמר", "רב", "חסדא", "יריחו", "דכתיב", "(יהושע", "ו,", "יז)", "והיתה", "העיר", "חרם", "לה'", "וישבע", "יהושע", "בעת", "ההיא", "לאמר", "ארור", "האיש", "לפני", "ה'", "אשר", "יקום", "ובנה", "את", "העיר", "הזאת", "את", "יריחו", "בבכורו", "ייסדנה", "ובצעירו", "יציב", "דלתיה"]

abbrev forbidden (other attached : Bool) := other || !attached

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 21).take 1 = ["חסדא"]) else
  if p = «joshua» then decide ((words.drop 32).take 1 = ["יהושע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 4).take 4 = ["תלושין", "אסורין", "מחוברין", "מותרין"]) ∧
    (forbidden false a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 8).take 8 = ["של", "עיר", "אחרת", "בין", "תלושין", "בין", "מחוברין", "אסור"] ∧
     (words.drop 19).take 4 = ["אמר", "רב", "חסדא", "יריחו"]) ∧
    (forbidden o a = forbidden o (!a) ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

end Talmud.JerichoTreesException
