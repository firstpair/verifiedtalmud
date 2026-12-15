import VerifiedTalmud.Catalog
/-! 18b:3–4. The flag says the view is that of the Rabbis who disagree with Sumkhos; Rava’s question is asked only on that view. The number is the full damage, here 100. Sumkhos has full damage paid; the Rabbis who disagree have half. -/
namespace Talmud.PebblesAndSumkhos
open Catalog

def paragraph3 : List String := ["אלא", "הא", "דבעי", "רבא", "יש", "העדאה", "לצרורות", "או", "אין", "העדאה", "לצרורות", "אי", "לרבנן", "אין", "העדאה", "לצרורות", "אי", "לרבי", "אלעזר", "יש", "העדאה", "לצרורות"]
def paragraph4 : List String := ["אמר", "לך", "רבא", "כי", "מיבעיא", "לי", "לדידי", "אליבא", "דרבנן", "דפליגי", "עליה", "דסומכוס", "אבל", "הכא", "בין", "לרבנן", "בין", "לרבי", "אלעזר", "כסומכוס", "סבירא", "להו", "דאמר", "צרורות", "נזק", "שלם", "משלם"]

def words : List String := paragraph3 ++ paragraph4
abbrev pebblePayment (p : Person) (damage : Nat) : Nat := if p = «sumkhos» then damage else damage / 2
abbrev ravaAsks (p : Person) (rabbisView : Bool) : Bool := decide (p = «rava») && rabbisView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  if p = «sumkhos» then decide ((words.drop 33).take 1 = ["דסומכוס"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 2).take 5 = ["דבעי", "רבא", "יש", "העדאה", "לצרורות"]) ∧
    (ravaAsks «rava» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 45).take 4 = ["צרורות", "נזק", "שלם", "משלם"]) ∧
    (pebblePayment «sumkhos» 100 = 100 ∧ pebblePayment «rava» 100 = 50) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PebblesAndSumkhos
