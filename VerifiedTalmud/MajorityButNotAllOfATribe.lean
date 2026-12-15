import VerifiedTalmud.Catalog
/-! 15b:13. Only a majority of a tribe to be judged an idolatrous city, but not all of it. Rabbi Yonatan here is the Tanna. The first flag is a majority; the second the whole tribe. Rav Mattana explains the case under discussion, where the tribe as a whole is not the idolatrous city; without a majority there is none. -/
namespace Talmud.MajorityButNotAllOfATribe
open Catalog

def words : List String := ["ואפילו", "ר'", "יונתן", "לא", "קאמר", "אלא", "רובו", "אבל", "כולו", "לא", "אמר", "רב", "מתנה", "הכא"]

abbrev idolatrousCity (majority whole : Bool) : Bool := majority && !whole

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 1).take 2 = ["ר'", "יונתן"]) else
  if p = «rav-matenah» then decide ((words.drop 11).take 2 = ["רב", "מתנה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 3).take 7 = ["לא", "קאמר", "אלא", "רובו", "אבל", "כולו", "לא"]) ∧
    (idolatrousCity true false = true ∧ idolatrousCity m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 10).take 4 = ["אמר", "רב", "מתנה", "הכא"]) ∧
    (idolatrousCity false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MajorityButNotAllOfATribe
