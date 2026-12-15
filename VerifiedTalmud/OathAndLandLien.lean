import VerifiedTalmud.Catalog
/-! 4b:10. The first flag marks a lien on land, the second a document that supports the claimant. There the document supports him, so no oath is owed. The document is a lien on land, and one does not take an oath on denial of a lien on land. -/
namespace Talmud.OathAndLandLien
open Catalog

def words : List String := ["אלא", "קשיא", "לרבי", "חייא", "שאני", "התם", "דקא", "מסייע", "ליה", "שטרא", "א\"נ", "משום", "דהוה", "ליה", "שטר", "שעבוד", "קרקעות", "ואין", "נשבעין", "על", "כפירת", "שעבוד", "קרקעות"]

abbrev oathOwed (landLien documentSupports : Bool) : Bool := !landLien && !documentSupports

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 2).take 2 = ["לרבי", "חייא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 6).take 4 = ["דקא", "מסייע", "ליה", "שטרא"]) ∧
    (oathOwed l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 17).take 6 = ["ואין", "נשבעין", "על", "כפירת", "שעבוד", "קרקעות"]) ∧
    (oathOwed true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OathAndLandLien
