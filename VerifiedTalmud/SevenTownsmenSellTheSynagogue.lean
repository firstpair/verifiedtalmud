import VerifiedTalmud.Catalog
/-! 26a:17. The flags mark a sale by the seven town representatives and that it was made before an assembly of the townspeople. Rava says the limits apply only without both. Rava; a sale by the seven alone, without the assembly, stays restricted. -/
namespace Talmud.SevenTownsmenSellTheSynagogue
open Catalog

def words : List String := ["אמר", "רבא", "לא", "שנו", "אלא", "שלא", "מכרו", "שבעה", "טובי", "העיר", "במעמד", "אנשי", "העיר", "אבל", "מכרו", "שבעה", "טובי", "העיר", "במעמד", "אנשי", "העיר", "אפילו"]

abbrev unrestricted (seven assembly : Bool) : Bool := seven && assembly
abbrev limiter : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 8 = ["אבל", "מכרו", "שבעה", "טובי", "העיר", "במעמד", "אנשי", "העיר"]) ∧
    (unrestricted s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבא", "לא", "שנו", "אלא"]) ∧
    (limiter = «rava» ∧ unrestricted true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenTownsmenSellTheSynagogue
