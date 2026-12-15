import VerifiedTalmud.Catalog
/-! 103a:8–9. Borrowed for “this orchard”, it digs only that one; for “an orchard”, any one he wishes; for “orchards”, all of them. The flags mark a named orchard and a plural request. Lent “this pit” that fell, he may not rebuild it; lent “a pit” that fell, he may. The flags mark a named pit and its collapse. -/
namespace Talmud.HoeForThisOrchard
open Catalog

def paragraph8 : List String := ["אמר", "רבא", "האי", "מאן", "דאמר", "ליה", "לחבריה", "אושלן", "מרא", "למירפק", "ביה", "האי", "פרדיסא", "רפיק", "ביה", "ההוא", "פרדיסא", "פרדיסא", "רפיק", "ביה", "כל", "פרדיסא", "דבעי", "פרדיסי", "רפיק", "ואזיל", "כל", "פרדיסי", "דאית", "ליה", "ומהדר", "ליה", "קתיה"]
def paragraph9 : List String := ["אמר", "רב", "פפא", "האי", "מאן", "דאמר", "ליה", "לחבריה", "אושלן", "האי", "גרגותא", "ונפלה", "לא", "בני", "לה", "גרגותא", "ונפלה", "בני", "לה", "בי", "גרגותא", "כרי", "ואזיל", "כמה", "גרגותי", "בארעיה", "עד", "דמתרמי", "ליה", "וצריך", "למיקני", "מיניה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayUseOther (named plural : Bool) : Bool := !named || plural
abbrev rebuilds (thisPit fell : Bool) : Bool := !thisPit && fell

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 33).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 18).take 5 = ["רפיק", "ביה", "כל", "פרדיסא", "דבעי"]) ∧
    (mayUseOther true false = false ∧ mayUseOther false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 48).take 4 = ["גרגותא", "ונפלה", "בני", "לה"]) ∧
    (rebuilds true f = false ∧ rebuilds false true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HoeForThisOrchard
