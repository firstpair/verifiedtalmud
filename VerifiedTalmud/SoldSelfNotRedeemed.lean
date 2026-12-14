import VerifiedTalmud.Catalog
/-! 46b:16. The flag records that the person sold himself. Qualifications discussed after this paragraph are not modeled. The debtors of Bei Mikhsei are compared with one who sold himself. -/
namespace Talmud.SoldSelfNotRedeemed
open Catalog

def words : List String := ["הנהו", "בני", "בי", "מיכסי", "דיזפי", "זוזי", "מעובדי", "כוכבים", "ולא", "הוה", "להו", "למפרעינהו", "אתו", "וקא", "גרבי", "להו", "אתו", "לקמיה", "דרב", "הונא", "אמר", "להו", "מאי", "איעביד", "לכו", "דתנן", "המוכר", "את", "עצמו", "ואת", "בניו", "לעובדי", "כוכבים", "אין", "פודין", "אותו"]

abbrev redeemed (soldSelf : Bool) := !soldSelf

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 19).take 1 = ["הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 26).take 10 = ["המוכר", "את", "עצמו", "ואת", "בניו", "לעובדי", "כוכבים", "אין", "פודין", "אותו"]) ∧
    (redeemed s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 4).take 8 = ["דיזפי", "זוזי", "מעובדי", "כוכבים", "ולא", "הוה", "להו", "למפרעינהו"]) ∧
    (redeemed a = redeemed b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SoldSelfNotRedeemed
