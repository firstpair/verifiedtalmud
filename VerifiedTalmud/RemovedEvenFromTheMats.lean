import VerifiedTalmud.Catalog
/-! 67b:8. The flags mark that local custom allows removal and that the lender lifted the dates into baskets. Mar Zutra, in Rav Pappa’s name, says the lender is removed even from dates spread on the mats. Same flags. Once he lifted them into baskets he acquired them, whatever the custom. -/
namespace Talmud.RemovedEvenFromTheMats
open Catalog

def words : List String := ["ואמר", "מר", "זוטרא", "משמיה", "דרב", "פפא", "האי", "משכנתא", "באתרא", "דמסלקי", "מסלקי", "ליה", "ואפילו", "מתמרי", "דאבודיא", "ואי", "אגבהנהו", "בסיסני", "קננהו", "ולמאן", "דאמר", "כליו", "של", "לוקח", "ברשות", "מוכר", "קנה", "לוקח", "אפילו", "דלא", "אגבהנהו", "בסיסני", "קננהו:"]

abbrev lenderKeeps (removableCustom inBaskets : Bool) : Bool := !removableCustom || inBaskets

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-pappa» then decide ((words.drop 4).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 8).take 7 = ["באתרא", "דמסלקי", "מסלקי", "ליה", "ואפילו", "מתמרי", "דאבודיא"]) ∧
    (b = false → lenderKeeps true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 15).take 4 = ["ואי", "אגבהנהו", "בסיסני", "קננהו"]) ∧
    (lenderKeeps r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RemovedEvenFromTheMats
