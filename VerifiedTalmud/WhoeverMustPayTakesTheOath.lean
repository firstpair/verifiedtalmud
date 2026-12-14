import VerifiedTalmud.Catalog
/-! 106a:10. The flags mark that he is a defendant of this kind and that he swore. Then he swears and does not pay. The Gemara reads Rav’s verse this way. The flags mark that he would have to pay and that a claim is brought against him. He who would pay is the one who swears. -/
namespace Talmud.WhoeverMustPayTakesTheOath
open Catalog

def words : List String := ["והא", "רב", "קרא", "קאמר", "אמרי", "קרא", "לכל", "הנשבעין", "שבתורה", "נשבעין", "ולא", "משלמין", "הוא", "דאתא", "ולקח", "בעליו", "ולא", "ישלם", "מי", "שעליו", "לשלם", "הוא", "נשבע"]

abbrev swearsNotPays (bailee swore : Bool) : Bool := bailee && swore
abbrev oathTaker (owesPayment claims : Bool) : Bool := owesPayment && claims

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "קרא"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 9).take 3 = ["נשבעין", "ולא", "משלמין"]) ∧
    (swearsNotPays b s = true ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (o c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 18).take 5 = ["מי", "שעליו", "לשלם", "הוא", "נשבע"]) ∧
    (oathTaker o c = true ↔ o = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

end Talmud.WhoeverMustPayTakesTheOath
