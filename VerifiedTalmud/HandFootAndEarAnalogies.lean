import VerifiedTalmud.Catalog
/-! 10a:6–9. Rava reads the leper’s right thumb, toe and ear as three verbal analogies: hand to the handful of the meal offering, foot to ḥalitza, ear to the piercing of the Hebrew slave. The first flag says the priest uses his right hand, the second that the rite is the leper’s oil. The extra mention of the left disqualifies the priest’s right hand in the leper’s rite, against the a fortiori argument that would permit it. -/
namespace Talmud.HandFootAndEarAnalogies
open Catalog

def paragraph6 : List String := ["אלא", "אמר", "רבא", "יד", "יד", "לקמיצה"]
def paragraph7 : List String := ["רגל", "רגל", "לחליצה"]
def paragraph8 : List String := ["אוזן", "אוזן", "לרציעה"]
def paragraph9 : List String := ["שמאלית", "(העני)", "למאי", "אתא", "אמר", "רב", "שישא", "בריה", "דרב", "אידי", "ליפסול", "ימין", "דכהן", "במצורע", "שלא", "תאמר", "ומה", "במקום", "שלא", "נתרבתה", "שמאל", "נתרבתה", "ימין", "במקום", "שנתרבתה", "שמאל", "אינו", "דין", "שנתרבתה", "ימין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev analogies : List (String × String) := [("hand", "handful"), ("foot", "halitza"), ("ear", "piercing")]
abbrev priestHandFit (rightHand leperRite : Bool) : Bool := !(rightHand && leperRite)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 16).take 6 = ["אמר", "רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 0).take 6 = ["אלא", "אמר", "רבא", "יד", "יד", "לקמיצה"]) ∧
    (analogies.length = 3 ∧ ("foot", "halitza") ∈ analogies) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 22).take 4 = ["ליפסול", "ימין", "דכהן", "במצורע"]) ∧
    (priestHandFit true true = false ∧ priestHandFit false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HandFootAndEarAnalogies
