import VerifiedTalmud.Catalog
/-! 34b:11–12. The flags mark that the reeds are hard and that the plant is a reed. Hard reeds are trees; soft reeds are herbs. The flags mark white cassia and cassia. White cassia is a tree; ordinary cassia is an herb. -/
namespace Talmud.HardReedsAndWhiteCassia
open Catalog

def paragraph11 : List String := ["אלא", "ש\"מ", "כאן", "בעוזרדין", "כאן", "בשאין", "עוזרדין", "ש\"מ"]
def paragraph12 : List String := ["וקידה", "מין", "ירק", "הוא", "והתנן", "אין", "מרכיבין", "פגם", "ע\"ג", "קידה", "לבנה", "מפני", "שהוא", "ירק", "באילן", "אמר", "רב", "פפא", "קידה", "לחוד", "וקידה", "לבנה", "לחוד:"]

def words : List String := paragraph11 ++ paragraph12
abbrev treeSpecies (hard reed : Bool) : Bool := reed && hard
abbrev cassiaIsTree (white cassia : Bool) : Bool := cassia && white

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 23).take 4 = ["אמר", "רב", "פפא", "קידה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 5 = ["כאן", "בעוזרדין", "כאן", "בשאין", "עוזרדין"]) ∧
    (treeSpecies true true = true ∧ treeSpecies false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 26).take 4 = ["קידה", "לחוד", "וקידה", "לבנה"]) ∧
    (cassiaIsTree true true = true ∧ cassiaIsTree false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HardReedsAndWhiteCassia
