import VerifiedTalmud.Catalog
/-! 61a:3–5. The flags record that the right sandal was handed over and that the rule is to begin with the left. The flags record that shoes follow tefillin and that tefillin go on the left. -/
namespace Talmud.WhichSandalFirst
open Catalog

def paragraph3 : List String := ["ואף", "רבי", "יוחנן", "סבר", "לה", "להא", "דרב", "הונא", "דאמר", "ליה", "ר'", "יוחנן", "לרב", "שמן", "בר", "אבא", "הב", "לי", "מסנאי", "יהב", "ליה", "דימין", "אמר", "ליה", "עשיתו", "מכה"]
def paragraph4 : List String := ["ודילמא", "כחייא", "בר", "רב", "ס\"ל", "והכי", "קאמר", "עשית", "של", "שמאל", "מכה"]
def paragraph5 : List String := ["ואזדא", "רבי", "יוחנן", "לטעמיה", "דאמר", "ר'", "יוחנן", "כתפילין", "כך", "מנעלין", "מה", "תפילין", "בשמאל", "אף", "מנעלין", "בשמאל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mistake (handedRight leftFirstRule : Bool) := handedRight && leftFirstRule
abbrev leftFirst (asTefillin tefillinOnLeft : Bool) := asTefillin && tefillinOnLeft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["ואף", "רבי", "יוחנן", "סבר"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 3 = ["להא", "דרב", "הונא"]) else
  if p = «rav-shemen-bar-abba» then decide ((words.drop 12).take 4 = ["לרב", "שמן", "בר", "אבא"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 27).take 3 = ["כחייא", "בר", "רב"]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 16).take 10 = ["הב", "לי", "מסנאי", "יהב", "ליה", "דימין", "אמר", "ליה", "עשיתו", "מכה"]) ∧
    (mistake h r = true ↔ h = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (a t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 47).take 6 = ["מה", "תפילין", "בשמאל", "אף", "מנעלין", "בשמאל"]) ∧
    (leftFirst a t = true ↔ a = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.WhichSandalFirst
