import VerifiedTalmud.Catalog
/-! 16b:8. A deed of transfer binds him from the writing. The first flag says the lien starts at writing, the second that a paid deed would have been torn. Had he repaid, he would have torn the deed; a deed found whole is returned to its owner. -/
namespace Talmud.FoundDeedOfTransfer
open Catalog

def words : List String := ["אמר", "שמואל", "המוצא", "שטר", "הקנאה", "בשוק", "יחזירו", "לבעלים", "דאי", "משום", "דכתב", "ללות", "ולא", "לוה", "הא", "שעבד", "נפשיה", "ואי", "משום", "פרעון", "לא", "חיישינן", "לפרעון", "דאם", "איתא", "דפרעיה", "מקרע", "הוה", "קרע", "ליה"]

abbrev returnIt (lienFromWriting tornIfPaid : Bool) : Bool := lienFromWriting && tornIfPaid

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["אמר", "שמואל", "המוצא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 9 = ["דאי", "משום", "דכתב", "ללות", "ולא", "לוה", "הא", "שעבד", "נפשיה"]) ∧
    (returnIt true true = true ∧ returnIt false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 7 = ["דאם", "איתא", "דפרעיה", "מקרע", "הוה", "קרע", "ליה"]) ∧
    (returnIt l false = false ∧ returnIt true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FoundDeedOfTransfer
