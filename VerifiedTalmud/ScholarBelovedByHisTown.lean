import VerifiedTalmud.Catalog
/-! 105b:6. The flag says he reproves them in matters of Heaven; Abaye says he is beloved only because he does not. Abaye denies that his love comes from superiority: one who reproves is not beloved, whatever his stature. -/
namespace Talmud.ScholarBelovedByHisTown
open Catalog

def words : List String := ["אמר", "אביי", "האי", "צורבא", "מרבנן", "דמרחמין", "ליה", "בני", "מתא", "לאו", "משום", "דמעלי", "טפי", "אלא", "משום", "דלא", "מוכח", "להו", "במילי", "דשמיא"]

abbrev beloved (p : Person) (reproves : Bool) : Bool := if p = «abaye» then !reproves else true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 7 = ["אלא", "משום", "דלא", "מוכח", "להו", "במילי", "דשמיא"]) ∧
    (beloved «abaye» a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 4 = ["לאו", "משום", "דמעלי", "טפי"]) ∧
    (beloved «abaye» true = false ∧ beloved «abaye» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScholarBelovedByHisTown
