import VerifiedTalmud.Catalog
/-! 26b:2. The flags record purchase from the seven town leaders and the presence of the townspeople. Rav Ashi states the two conditions together. -/
namespace Talmud.SynagogueMoundSale
open Catalog

def words : List String := ["רבינא", "הוה", "ליה", "ההוא", "תילא", "דבי", "כנישתא", "אתא", "לקמיה", "דרב", "אשי", "אמר", "ליה", "מהו", "למיזרעה", "אמר", "ליה", "זיל", "זבניה", "משבעה", "טובי", "העיר", "במעמד", "אנשי", "העיר", "וזרעה"]

abbrev maySow (fromSeven publicly : Bool) := fromSeven && publicly

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 10).take 1 = ["אשי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 17).take 9 = ["זיל", "זבניה", "משבעה", "טובי", "העיר", "במעמד", "אנשי", "העיר", "וזרעה"]) ∧
    (maySow a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 13).take 2 = ["מהו", "למיזרעה"]) ∧
    (maySow a false = false ∧ maySow false b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SynagogueMoundSale
