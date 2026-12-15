import VerifiedTalmud.Catalog
/-! 104b:10–11. The flags mark that the father swore falsely and that he admitted it. Rav Naḥman (ben Ya’akov, the plain name): heirs pay the fifth where he admitted, not where he did not. The flags mark that the baraita discusses the fifth and that he admitted. Since it turns to the fifth, the principal is paid even without admission, which the answer cannot explain. -/
namespace Talmud.HeirsAndTheAddedFifth
open Catalog

def paragraph10 : List String := ["אמר", "רב", "נחמן", "לא", "קשיא", "כאן", "שהודה", "כאן", "שלא", "הודה"]
def paragraph11 : List String := ["אי", "לא", "הודה", "קרן", "נמי", "לא", "משלם", "וכי", "תימא", "הכי", "נמי", "דלא", "משלם", "והא", "מדקא", "מהדר", "אחומש", "למימרא", "דקרן", "משלם"]

def words : List String := paragraph10 ++ paragraph11
abbrev heirsPayFifth (fatherSwore admitted : Bool) : Bool := fatherSwore && admitted
abbrev paysPrincipal (fifthDiscussed admitted : Bool) : Bool := fifthDiscussed || admitted

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 5 = ["כאן", "שהודה", "כאן", "שלא", "הודה"]) ∧
    (heirsPayFifth s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 24).take 6 = ["מדקא", "מהדר", "אחומש", "למימרא", "דקרן", "משלם"]) ∧
    (paysPrincipal true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HeirsAndTheAddedFifth
