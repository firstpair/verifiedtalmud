import VerifiedTalmud.Catalog
/-! 147b:2. The flags mark a deathbed gift and the rabbinic enactment. Rava says in Rav Naḥman’s name that it is valid without an act of acquisition only by rabbinic law. The flags mark a man on his deathbed and the risk that he will become distraught. Lest he become distraught if his wishes are not carried out, they made his word effective. -/
namespace Talmud.DeathbedGiftByRabbinicLaw
open Catalog

def words : List String := ["רבא", "אמר", "רב", "נחמן", "מתנת", "שכיב", "מרע", "מדרבנן", "בעלמא", "היא", "שמא", "תטרף", "דעתו", "עליו"]

abbrev validWithoutAct (deathbed rabbinicEnactment : Bool) : Bool := deathbed && rabbinicEnactment
abbrev enactmentNeeded (deathbed distressRisk : Bool) : Bool := deathbed && distressRisk

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (d r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 6 = ["מתנת", "שכיב", "מרע", "מדרבנן", "בעלמא", "היא"]) ∧
    (validWithoutAct d r = true ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (d s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 4 = ["שמא", "תטרף", "דעתו", "עליו"]) ∧
    (enactmentNeeded d s = true ↔ d = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.DeathbedGiftByRabbinicLaw
