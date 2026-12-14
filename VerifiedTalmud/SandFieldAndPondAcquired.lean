import VerifiedTalmud.Catalog
/-! 67b:1. If one sold a sand field and a pond together and the buyer took possession of the sand field, he acquired the pond too. The first flag says both were in one sale, the second that he took possession of the sand field. There the fields share one soil; here sand field and pond serve different uses, so one might think possession of one does not reach the other. The first flag says the parts share one soil, the second that they have distinct uses. -/
namespace Talmud.SandFieldAndPondAcquired
open Catalog

def words : List String := ["אמר", "(רבה)", "אמר", "רב", "נחמן", "החזיק", "בחולסית", "קנה", "מצולה", "פשיטא", "דהא", "אמר", "שמואל", "מכר", "לו", "עשר", "שדות", "וכו'", "מהו", "דתימא", "התם", "הוא", "דסדנא", "דארעא", "חד", "הוא", "אבל", "הכא", "הא", "תשמישתא", "לחוד", "והא", "תשמישתא", "לחוד", "קא", "משמע", "לן:"]

abbrev acquiredPond (sameSale tookSandField : Bool) : Bool := sameSale && tookSandField
abbrev obviousCase (oneSoil distinctUse : Bool) : Bool := oneSoil && !distinctUse

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 3 = ["(רבה)", "אמר", "רב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 4 = ["אמר", "רב", "נחמן", "החזיק"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 3 = ["אמר", "שמואל", "מכר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 4 = ["החזיק", "בחולסית", "קנה", "מצולה"]) ∧
    (acquiredPond true true = true ∧ acquiredPond s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 6 = ["הא", "תשמישתא", "לחוד", "והא", "תשמישתא", "לחוד"]) ∧
    (obviousCase true true = false ∧ obviousCase true false = true ∧ obviousCase false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SandFieldAndPondAcquired
