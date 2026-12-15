import VerifiedTalmud.Catalog
/-! 95a:10–11. The number counts barrels, the flag says a single cask was sold. For an unspecified cellar the buyer accepts ten souring barrels in a hundred. Rabbi Ḥiyya: one who sells a barrel of wine gives wine that is all good, since a single cask is all one wine; no souring part is accepted. -/
namespace Talmud.WineCellarAndTenSourBarrels
open Catalog

def paragraph10 : List String := ["לעולם", "דא\"ל", "מרתף", "של", "יין", "סתם", "ותני", "ברישא", "דברייתא", "ומקבל", "עליו", "עשר", "קוססות", "למאה"]
def paragraph11 : List String := ["ובסתם", "מי", "מקבל", "והא", "תאני", "ר'", "חייא", "המוכר", "חבית", "יין", "לחברו", "נותן", "לו", "יין", "שכולו", "יפה", "שאני", "חבית", "דכולא", "חד", "חמרא", "הוא"]

def words : List String := paragraph10 ++ paragraph11
abbrev sourAllowed (barrels : Nat) (singleCask : Bool) : Nat := if singleCask then 0 else barrels / 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 17).take 4 = ["והא", "תאני", "ר'", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 9).take 5 = ["ומקבל", "עליו", "עשר", "קוססות", "למאה"]) ∧
    (sourAllowed 100 false = 10 ∧ sourAllowed 200 false = 20) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 21).take 9 = ["המוכר", "חבית", "יין", "לחברו", "נותן", "לו", "יין", "שכולו", "יפה"]) ∧
    (sourAllowed n true = 0) := by
  refine ⟨by decide, ?_⟩
  simp [sourAllowed]

end Talmud.WineCellarAndTenSourBarrels
