import VerifiedTalmud.Catalog
/-! 66b:1–2. The flags mark natron and sand; natron pulls out hairs and sand sticks, each leaving an interposition. The flags mark water heated by fire and water heated by the sun; both count as hot, and cold water, both flags false, is excluded. -/
namespace Talmud.HairWashedOnlyInHotWater
open Catalog

def paragraph1 : List String := ["לא", "תחוף", "לא", "בנתר", "ולא", "בחול", "בנתר", "משום", "דמקטף", "ובחול", "משום", "דמסריך"]
def paragraph2 : List String := ["ואמר", "אמימר", "משמיה", "דרבא", "אשה", "לא", "תחוף", "אלא", "בחמין", "אבל", "לא", "בצונן", "ואפילו", "בחמי", "חמה", "צונן", "מאי", "טעמא", "לא", "משום", "דקרירי", "ומשרו", "מזייא"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayWashWith (natron sand : Bool) := !natron && !sand
abbrev waterAllowed (fireHeated sunHeated : Bool) := fireHeated || sunHeated

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 13).take 3 = ["אמימר", "משמיה", "דרבא"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (n s : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["לא", "תחוף", "לא", "בנתר", "ולא", "בחול"]) ∧
    (mayWashWith true s = false ∧ mayWashWith n true = false ∧ mayWashWith false false = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 11 = ["אשה", "לא", "תחוף", "אלא", "בחמין", "אבל", "לא", "בצונן", "ואפילו", "בחמי", "חמה"]) ∧
    (waterAllowed false true = true ∧ waterAllowed true s = true ∧ waterAllowed false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HairWashedOnlyInHotWater
