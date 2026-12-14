import VerifiedTalmud.Catalog
/-! 38b:7–8. The flags mark a righteous man and his mention. Ravina’s colleague cites God’s mention of Abraham, followed by “Abraham shall become a great nation”. The flags mark the wicked and their naming. Lot pitched his tent near Sodom, and Sodom is named for wickedness. -/
namespace Talmud.MemoryOfTheRighteousNameOfTheWicked
open Catalog

def paragraph7 : List String := ["אמר", "ליה", "רבינא", "לההוא", "מרבנן", "דהוה", "מסדר", "אגדתא", "קמיה", "מנא", "הא", "מילתא", "דאמור", "רבנן", "זכר", "צדיק", "לברכה", "א\"ל", "דהא", "כתיב", "זכר", "צדיק", "לברכה", "מדאורייתא", "מנא", "לן", "דכתיב", "(בראשית", "יח,", "יז)", "וה'", "אמר", "המכסה", "אני", "מאברהם", "אשר", "אני", "עושה", "וכתיב", "(בראשית", "יח,", "יח)", "ואברהם", "היו", "יהיה", "לגוי", "גדול", "ועצום"]
def paragraph8 : List String := ["מנא", "הא", "מילתא", "דאמור", "רבנן", "שם", "רשעים", "ירקב", "א\"ל", "דהא", "כתיב", "ושם", "רשעים", "ירקב", "מדאורייתא", "מנא", "לן", "דכתיב", "(בראשית", "יג,", "יב)", "ויאהל", "עד", "סדום", "וכתיב", "ואנשי", "סדום", "רעים", "וחטאים", "לה'", "מאד"]

def words : List String := paragraph7 ++ paragraph8
abbrev blessed (righteous mentioned : Bool) := righteous && mentioned
abbrev rots (wicked named : Bool) := wicked && named

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 2 = ["רבינא", "לההוא"]) else
  if p = «abraham» then decide ((words.drop 42).take 2 = ["ואברהם", "היו"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 14).take 3 = ["זכר", "צדיק", "לברכה"]) ∧
    (blessed true true = true ∧ blessed r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 59).take 3 = ["ושם", "רשעים", "ירקב"]) ∧
    (rots true true = true ∧ rots false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MemoryOfTheRighteousNameOfTheWicked
