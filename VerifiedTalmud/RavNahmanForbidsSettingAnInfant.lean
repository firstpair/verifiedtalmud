import VerifiedTalmud.Catalog
/-! 123a:18. The flags mark that one follows Rav Sheshet and that one aligns the infant’s limbs. Rav Naḥman forbids the act and Rav Sheshet permits it, so aligning is allowed only on Rav Sheshet’s view. The flags mark that he cites a mishna and that the mishna’s case is analogous to aligning a limb. His proof stands only if both hold; the mishna itself (“one may not make…”) continues on the next folio. -/
namespace Talmud.RavNahmanForbidsSettingAnInfant
open Catalog

def words : List String := ["אסובי", "ינוקא", "רב", "נחמן", "אסיר", "ורב", "ששת", "שרי", "אמר", "רב", "נחמן", "מנא", "אמינא", "לה", "דתנן", "אין", "עושין"]

abbrev mayAlignInfant (followsSheshet alignsLimbs : Bool) : Bool := followsSheshet || !alignsLimbs
abbrev provenFromMishna (citesMishna analogyHolds : Bool) : Bool := citesMishna && analogyHolds

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 6).take 1 = ["ששת"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 8 = ["אסובי", "ינוקא", "רב", "נחמן", "אסיר", "ורב", "ששת", "שרי"]) ∧
    (mayAlignInfant s a = false ↔ s = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (c a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 8).take 7 = ["אמר", "רב", "נחמן", "מנא", "אמינא", "לה", "דתנן"]) ∧
    (provenFromMishna c a = true ↔ c = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.RavNahmanForbidsSettingAnInfant
