import VerifiedTalmud.Catalog
/-! 32a:7–8. The flags mark that the silk was torn at the seam and that the father had waived his honor. Rav Huna waived it, so an angry son would not have sinned; without the waiver the test is not permitted. He tore it at the seam, which can be repaired; a tear elsewhere would have been wasteful and the model forbids it. -/
namespace Talmud.RavHunaTearsSilkAtTheSeam
open Catalog

def paragraph7 : List String := ["וכי", "הא", "דרבה", "בר", "רב", "הונא", "דרב", "הונא", "קרע", "שיראי", "באנפי", "רבה", "בריה", "אמר", "איזול", "איחזי", "אי", "רתח", "אי", "לא", "רתח", "ודלמא", "רתח", "וקעבר", "(ויקרא", "יט,", "יד)", "אלפני", "עור", "לא", "תתן", "מכשול", "דמחיל", "ליה", "ליקריה"]
def paragraph8 : List String := ["והא", "קעבר", "משום", "(דברים", "כ,", "יט)", "בל", "תשחית", "דעבד", "ליה", "בפומבייני", "ודילמא", "משום", "הכי", "לא", "רתח", "דעבד", "ליה", "בשעת", "ריתחיה"]

def words : List String := paragraph7 ++ paragraph8
abbrev testPermitted (tornAtSeam sonWaivedHonor : Bool) : Bool := tornAtSeam && sonWaivedHonor

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 6).take 3 = ["דרב", "הונא", "קרע"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 2).take 4 = ["דרבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 32).take 3 = ["דמחיל", "ליה", "ליקריה"]) ∧
    (testPermitted s false = false ∧ testPermitted true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 43).take 3 = ["דעבד", "ליה", "בפומבייני"]) ∧
    (testPermitted false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RavHunaTearsSilkAtTheSeam
