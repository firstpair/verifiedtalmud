import VerifiedTalmud.Catalog
/-! 21b:5–6. View 0 is Ḥizkiya, 1 Rabbi Abbahu. The flag says the verse uses the passive form “shall not be eaten”. For Ḥizkiya only the passive form adds a ban on benefit. Every form of “shall not eat” bans both eating and benefit unless the verse makes an exception, as it did for a carcass. -/
namespace Talmud.PassiveVerbAndBenefitFromLeaven
open Catalog

def paragraph5 : List String := ["אמר", "חזקיה", "מנין", "לחמץ", "בפסח", "שאסור", "בהנאה", "שנאמר", "(שמות", "יג,", "ג)", "לא", "יאכל", "חמץ", "לא", "יהא", "בו", "היתר", "אכילה", "טעמא", "דכתב", "רחמנא", "לא", "יאכל", "חמץ", "הא", "לא", "כתב", "לא", "יאכל", "הוה", "אמינא", "איסור", "אכילה", "משמע", "איסור", "הנאה", "לא", "משמע"]
def paragraph6 : List String := ["ופליגא", "דר'", "אבהו", "דא\"ר", "אבהו", "כל", "מקום", "שנאמר", "לא", "יאכל", "לא", "תאכל", "לא", "תאכלו", "אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה", "(משמע)", "עד", "שיפרט", "לך", "הכתוב", "כדרך", "שפרט", "לך", "בנבילה"]

def words : List String := paragraph5 ++ paragraph6
abbrev benefitBanned (view : Nat) (passiveForm : Bool) : Bool := if view = 0 then passiveForm else true

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 3 = ["אמר", "חזקיה", "מנין"]) else
  if p = «rabbi-abahu» then decide ((words.drop 43).take 4 = ["אבהו", "כל", "מקום", "שנאמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 14).take 5 = ["לא", "יהא", "בו", "היתר", "אכילה"]) ∧
    (benefitBanned 0 true = true ∧ benefitBanned 0 false = false ∧ benefitBanned 1 p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 53).take 6 = ["אחד", "איסור", "אכילה", "ואחד", "איסור", "הנאה"]) ∧
    (benefitBanned 1 false = true ∧ benefitBanned 1 false ≠ benefitBanned 0 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PassiveVerbAndBenefitFromLeaven
