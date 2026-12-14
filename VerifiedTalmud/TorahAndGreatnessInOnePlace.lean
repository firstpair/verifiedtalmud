import VerifiedTalmud.Catalog
/-! 36a:10–12. Map each king to the scholar the Gemara names as his match: David had Ira the Jairite, Solomon had Shimi ben Gera. With the same map: Hezekiah had Shebna, and Ezra had Nehemiah son of Hacaliah. -/
namespace Talmud.TorahAndGreatnessInOnePlace
open Catalog

def paragraph10 : List String := ["והא", "הוה", "דוד", "הוה", "עירא", "היאירי", "והא", "נח", "נפשיה", "כולהו", "שניה", "קאמרינן"]
def paragraph11 : List String := ["והא", "הוה", "שלמה", "הוה", "שמעי", "בן", "גרא", "והא", "קטליה", "כוליה", "שניה", "קאמרינן"]
def paragraph12 : List String := ["הא", "הוה", "חזקיה", "הוה", "שבנא", "והא", "איקטיל", "כולהו", "שניה", "קאמרינן", "והא", "הוה", "עזרא", "הוה", "נחמיה", "בן", "חכליה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev peerOf (p : Person) : Person := if p = «king-david» then «ira-the-jairite» else if p = «king-solomon» then «shimei» else if p = «hezekiah» then «shevna» else «nehemiah»

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 1).take 2 = ["הוה", "דוד"]) else
  if p = «ira-the-jairite» then decide ((words.drop 4).take 2 = ["עירא", "היאירי"]) else
  if p = «king-solomon» then decide ((words.drop 14).take 1 = ["שלמה"]) else
  if p = «shimei» then decide ((words.drop 16).take 3 = ["שמעי", "בן", "גרא"]) else
  if p = «hezekiah» then decide ((words.drop 26).take 1 = ["חזקיה"]) else
  if p = «shevna» then decide ((words.drop 28).take 1 = ["שבנא"]) else
  if p = «ezra» then decide ((words.drop 36).take 1 = ["עזרא"]) else
  if p = «nehemiah» then decide ((words.drop 38).take 3 = ["נחמיה", "בן", "חכליה"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «ira-the-jairite» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «shimei» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «shevna» = true ∧
     inPassage «ezra» = true ∧
     inPassage «nehemiah» = true ∧
     (words.drop 12).take 7 = ["והא", "הוה", "שלמה", "הוה", "שמעי", "בן", "גרא"]) ∧
    (peerOf «king-david» = «ira-the-jairite» ∧ peerOf «king-solomon» = «shimei») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «ira-the-jairite» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «shimei» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «shevna» = true ∧
     inPassage «ezra» = true ∧
     inPassage «nehemiah» = true ∧
     (words.drop 25).take 4 = ["הוה", "חזקיה", "הוה", "שבנא"]) ∧
    (peerOf «hezekiah» = «shevna» ∧ peerOf «ezra» = «nehemiah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahAndGreatnessInOnePlace
