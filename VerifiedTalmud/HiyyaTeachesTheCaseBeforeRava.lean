import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TheUncertainCarcassAndTheVoluntaryOffering
/-! 25a:21. Ḥiyya teaches before Rava. Keep this speaker scoped to the encounter. The five words opening Keritot 25b introduce the provisional guilt offering and a carcass. Use the Sages’ two-part test in the compiled continuation on 25b. With the intentional penalty condition absent for the carcass, varying the other condition cannot suffice. -/
namespace Talmud.HiyyaTeachesTheCaseBeforeRava
open Catalog

def words : List String := ["תני", "רבי", "חייא", "קמיה", "דרבא"]

abbrev transmission1245 := («hiyya-before-rava-keritot»,«rava»)
abbrev next1245 := Talmud.TheUncertainCarcassAndTheVoluntaryOffering.words.take 5

def inPassage (p : Person) : Bool :=
  if p = «hiyya-before-rava-keritot» then decide ((words.drop 1).take 2 = ["רבי", "חייא"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «hiyya-before-rava-keritot» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["תני", "רבי", "חייא", "קמיה", "דרבא"]) ∧
    (transmission1245 = («hiyya-before-rava-keritot»,«rava») ∧ «hiyya-before-rava-keritot» ≠ «rava» ∧ next1245 = ["אשם","תלוי","בא","על","הנבלה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «hiyya-before-rava-keritot» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["תני", "רבי", "חייא", "קמיה", "דרבא"]) ∧
    (Talmud.TheUncertainCarcassAndTheVoluntaryOffering.eligible false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HiyyaTeachesTheCaseBeforeRava
