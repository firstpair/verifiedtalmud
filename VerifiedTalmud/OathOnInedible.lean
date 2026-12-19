import VerifiedTalmud.Catalog
/-! 25a:1–2. Said. Oath on inedible not taught. -/
namespace Talmud.OathOnInedible
open Catalog

def paragraph1 : List String := ["בחטאת", "קאמרינן"]
def paragraph2 : List String := ["רבינא", "אמר", "כי", "קתני", "מידי", "דחייל", "אמידי", "דבר", "אכילה", "הוא", "שבועה", "דחיילא", "אמידי", "דלאו", "בר", "אכילה", "הוא", "לא", "קתני"]

def words : List String := paragraph1 ++ paragraph2
abbrev taught4275 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 2 = ["בחטאת", "קאמרינן"]) ∧
    (taught4275 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 12).take 9 = ["שבועה", "דחיילא", "אמידי", "דלאו", "בר", "אכילה", "הוא", "לא", "קתני"]) ∧
    (taught4275 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathOnInedible
