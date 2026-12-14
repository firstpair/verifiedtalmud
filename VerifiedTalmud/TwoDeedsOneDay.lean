import VerifiedTalmud.Catalog
/-! 94a:13. Ruling 1 is division between the holders and ruling 2 is the discretion of the judges. Let the two shares a and b make up the property t. Division is taken as equal shares. -/
namespace Talmud.TwoDeedsOneDay
open Catalog

def words : List String := ["אתמר", "ב'", "שטרות", "היוצאים", "ביום", "אחד", "רב", "אמר", "חולקין", "ושמואל", "אמר", "שודא", "דדייני"]

abbrev ruling (p : Person) : Option Nat := if p = «rav» then some 1 else if p = «shmuel-(amora)» then some 2 else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["רב", "אמר", "חולקין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 7 = ["רב", "אמר", "חולקין", "ושמואל", "אמר", "שודא", "דדייני"]) ∧
    (ruling «rav» = some 1 ∧ ruling «shmuel-(amora)» = some 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b t : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["שטרות", "היוצאים", "ביום", "אחד"]) ∧
    (a + b = t → a = b → 2 * a = t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoDeedsOneDay
