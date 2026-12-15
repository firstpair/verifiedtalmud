import VerifiedTalmud.Catalog
/-! 19a:8. The flags mark that we follow Rabbi Ḥanin and that the items lie in one vessel. He holds the joining is by Torah law; the view rejected here, taken from Rabbi Yoḥanan by the English, holds it is rabbinic. Rabbi Yoḥanan is not named in this paragraph, so he is not listed. The Bavli’s רבי חנין is the catalog entry rebbi-hanin. The number is the count of separate portions of incense in the spoon. “One spoon of ten shekels, full of incense”: the verse treats all that is in the one spoon as one, so any positive number of portions counts as one unit. -/
namespace Talmud.JoiningInTheSpoonByTorahLaw
open Catalog

def words : List String := ["אלמא", "קסבר", "צירוף", "דרבנן", "ופליגא", "דרבי", "חנין", "דאמר", "צירוף", "דאורייתא", "שנאמר", "(במדבר", "ז,", "יד)", "כף", "אחת", "עשרה", "זהב", "מלאה", "קטרת", "הכתוב", "עשה", "כל", "מה", "שבכף", "אחת"]

abbrev joinsByTorah (haninView inOneVessel : Bool) : Bool := haninView && inOneVessel
abbrev unitsInSpoon (pieces : Nat) : Nat := min pieces 1
abbrev spoonShekels : Nat := 10

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((words.drop 5).take 2 = ["דרבי", "חנין"]) else
  false

theorem textualCase (h v : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     (words.drop 8).take 2 = ["צירוף", "דאורייתא"]) ∧
    (joinsByTorah h v = true ↔ h = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases v <;> decide

theorem consequence (n : Nat) :
    (inPassage «rebbi-hanin» = true ∧
     (words.drop 14).take 6 = ["כף", "אחת", "עשרה", "זהב", "מלאה", "קטרת"]) ∧
    (n > 0 → unitsInSpoon n = 1 ∧ spoonShekels = 10) := by
  refine ⟨by decide, ?_⟩
  unfold unitsInSpoon spoonShekels
  omega

end Talmud.JoiningInTheSpoonByTorahLaw
