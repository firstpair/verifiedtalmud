import VerifiedTalmud.Catalog
/-! 31a:9–10. One would be the litigant and the others witnesses. The court offers two ways. The text spells the judge’s name רבא בר רב הונא; he is linked as Rabba bar Rav Huna. -/
namespace Talmud.KeepFarFromFalsehood
open Catalog

def paragraph9 : List String := ["מנין", "לשלשה", "שנושין", "מנה", "באחד", "שלא", "יהא", "אחד", "בעל", "דין", "ושנים", "עדים", "כדי", "שיוציאו", "מנה", "ויחלוקו", "ת\"ל", "מדבר", "שקר", "תרחק"]
def paragraph10 : List String := ["מנין", "לשנים", "שבאו", "לדין", "אחד", "לבוש", "סמרטוטין", "ואחד", "לבוש", "איצטלית", "בת", "מאה", "מנה", "שאומרין", "לו", "לבוש", "כמותו", "או", "הלבישהו", "כמותך", "ת\"ל", "מדבר", "שקר", "תרחק", "כי", "הוו", "אתו", "לקמיה", "דרבא", "בר", "רב", "הונא", "אמר", "להו", "שלופו", "פוזמוקייכו", "וחותו", "לדינא"]

def words : List String := paragraph9 ++ paragraph10
abbrev equalised (heDressesDown dressesOtherUp : Bool) := heDressesDown || dressesOtherUp

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 48).take 4 = ["דרבא", "בר", "רב", "הונא"]) else
  false

theorem textualCase (c l : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 0).take 5 = ["מנין", "לשלשה", "שנושין", "מנה", "באחד"]) ∧
    (c = 3 → l = 1 → c - l = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 35).take 5 = ["לבוש", "כמותו", "או", "הלבישהו", "כמותך"]) ∧
    (equalised a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.KeepFarFromFalsehood
