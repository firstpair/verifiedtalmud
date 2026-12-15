import VerifiedTalmud.Catalog
/-! 95a:12. Two stands for wine that is all good, one for wine of the quality sold in a shop. The first flag marks Rav Zevid’s version, the second the words “this cellar”. His version gives all good wine even for “this cellar of wine”; the earlier baraita gives shop wine. Ten souring barrels in each hundred; in a cellar of three hundred, thirty. -/
namespace Talmud.RavZevidOnTheWineCellar
open Catalog

def words : List String := ["והא", "תני", "רב", "זביד", "דבי", "ר'", "אושעיא", "מרתף", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "שכולו", "יפה", "מרתף", "זה", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "שכולו", "יפה", "ומקבל", "עליו", "עשר", "קוססו'", "למאה"]

abbrev quality (zevidVersion saidThis : Bool) : Nat := if zevidVersion || !saidThis then 2 else 1
abbrev souringAllowed (barrels perHundred : Nat) : Nat := barrels * perHundred / 100

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 2).take 2 = ["רב", "זביד"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 4).take 3 = ["דבי", "ר'", "אושעיא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 18).take 12 = ["מרתף", "זה", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "שכולו", "יפה"]) ∧
    (quality true t = 2 ∧ quality false true = 1) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 30).take 5 = ["ומקבל", "עליו", "עשר", "קוססו'", "למאה"]) ∧
    (souringAllowed 100 10 = 10 ∧ souringAllowed 300 10 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavZevidOnTheWineCellar
