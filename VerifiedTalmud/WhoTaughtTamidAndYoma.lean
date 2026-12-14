import VerifiedTalmud.Catalog
/-! 14b:3–5. Number tractate Tamid 1 and the order of Yoma 2. One at the north-east corner and two, one after the other, at the south-west. -/
namespace Talmud.WhoTaughtTamidAndYoma
open Catalog

def paragraph3 : List String := ["אמר", "רב", "הונא", "מאן", "תנא", "תמיד", "רבי", "שמעון", "איש", "המצפה", "הוא", "והא", "איפכא", "שמעינן", "ליה", "דתנן", "בא", "לו", "לקרן", "מזרחית", "צפונית", "נותן", "מזרחה", "צפונה", "מערבית", "דרומית", "נותן", "מערבה", "דרומה"]
def paragraph4 : List String := ["ותני", "עלה", "רבי", "שמעון", "איש", "המצפה", "משנה", "בתמיד", "מזרחית", "צפונית", "נותן", "מזרחה", "צפונה", "מערבית", "דרומית", "נותן", "מערבה", "ואחר", "כך", "נותן", "דרומה"]
def paragraph5 : List String := ["אלא", "אמר", "ר'", "יוחנן", "מאן", "תנא", "סדר", "יומא", "רבי", "שמעון", "איש", "המצפה", "הוא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev assigns (p : Person) : Nat := if p = «rav-huna» then 1 else if p = «rabbi-yochanan-b-napacha» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rebbi-simeon-from-mitzpeh» then decide ((words.drop 6).take 4 = ["רבי", "שמעון", "איש", "המצפה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 53).take 3 = ["יוחנן", "מאן", "תנא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rebbi-simeon-from-mitzpeh» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 8 = ["מאן", "תנא", "תמיד", "רבי", "שמעון", "איש", "המצפה", "הוא"] ∧
     (words.drop 54).take 9 = ["מאן", "תנא", "סדר", "יומא", "רבי", "שמעון", "איש", "המצפה", "הוא"]) ∧
    (assigns «rav-huna» = 1 ∧ assigns «rabbi-yochanan-b-napacha» = 2 ∧ assigns «rav-huna» ≠ assigns «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (first second : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rebbi-simeon-from-mitzpeh» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 8 = ["מערבית", "דרומית", "נותן", "מערבה", "ואחר", "כך", "נותן", "דרומה"]) ∧
    (first = 1 → second = 2 → first + second = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WhoTaughtTamidAndYoma
