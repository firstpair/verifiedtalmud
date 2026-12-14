import VerifiedTalmud.Catalog
/-! 35a:23. The flags mark gazing and disrespect. Gazing alone would not warrant it; the Gemara asks why they were struck. One says they bowed while still reaping; the other says they also spoke contemptuous words. -/
namespace Talmud.GazingAtTheArk
open Catalog

def words : List String := ["(שמואל", "א", "ו,", "יט)", "ויך", "באנשי", "בית", "שמש", "כי", "ראו", "בארון", "משום", "דראו", "ויך", "(אלהים)", "רבי", "אבהו", "ורבי", "אלעזר", "חד", "אמר", "קוצרין", "ומשתחוים", "היו", "וחד", "אמר", "מילי", "נמי", "אמור"]

abbrev struck (gazed disrespect : Bool) : Bool := gazed && disrespect

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 15).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 17).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 6 = ["כי", "ראו", "בארון", "משום", "דראו", "ויך"]) ∧
    (struck true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 3 = ["קוצרין", "ומשתחוים", "היו"]) ∧
    (struck true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GazingAtTheArk
