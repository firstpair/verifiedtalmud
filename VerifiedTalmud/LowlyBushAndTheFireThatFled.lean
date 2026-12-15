import VerifiedTalmud.Catalog
/-! 67a:5. The first flag says the tree is the lowest of trees, the second that it is the highest. The incantation says the Presence rested on the bush because it is lowest, not because it is highest. The first flag says the fire faced the righteous, the second that it is fire. The fire saw Ḥananya, Mishael and Azarya and fled from them; so may the fever flee. -/
namespace Talmud.LowlyBushAndTheFireThatFled
open Catalog

def words : List String := ["וכי", "פסק", "ליה", "ליתתיה", "ולפסקי", "ולימא", "הכי", "הסנה", "הסנה", "לאו", "משום", "דגביהת", "מכל", "אילני", "אשרי", "הקב\"ה", "שכינתיה", "עלך", "אלא", "משום", "דמייכת", "מכל", "אילני", "אשרי", "קודשא", "בריך", "הוא", "שכינתיה", "עלך", "וכי", "היכי", "דחמיתיה", "אשתא", "לחנניה", "מישאל", "ועזריה", "ועריקת", "מן", "קדמוהי", "כן", "תחמיניה", "אשתא", "לפלוני", "בר", "פלונית", "ותיערוק", "מן", "קדמוהי"]

abbrev restsOn (lowest highest : Bool) : Bool := lowest && !highest
abbrev fireFlees (righteous fire : Bool) : Bool := righteous && fire

def inPassage (p : Person) : Bool :=
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 33).take 3 = ["לחנניה", "מישאל", "ועזריה"]) else
  false

theorem textualCase (l h : Bool) :
    (inPassage «chananiah-mishael-and-azariah» = true ∧
     (words.drop 9).take 5 = ["לאו", "משום", "דגביהת", "מכל", "אילני"]) ∧
    (restsOn l h = true ↔ l = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

theorem consequence  :
    (inPassage «chananiah-mishael-and-azariah» = true ∧
     (words.drop 32).take 7 = ["אשתא", "לחנניה", "מישאל", "ועזריה", "ועריקת", "מן", "קדמוהי"]) ∧
    (fireFlees true true = true ∧ fireFlees false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LowlyBushAndTheFireThatFled
