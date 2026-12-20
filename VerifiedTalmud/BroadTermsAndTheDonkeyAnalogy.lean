import VerifiedTalmud.Catalog
/-! 54b:9, 54b:22–23. Double payment and returning lost property cite broad formulations directly. Unloading borrows the wider Sabbath scope through the shared term donkey. Compare two clues offered in the answers, absence of the prepositional prefix and addition relative to the first Decalogue. Either can explain the wider reading. The animal terms remain available for the subsequent analogies. -/
namespace Talmud.BroadTermsAndTheDonkeyAnalogy
open Catalog

def paragraph9 : List String := ["לתשלומי", "כפל", "כדאמרינן", "(שמות", "כב,", "ח)", "על", "כל", "דבר", "פשע", "כלל", "כל", "דבר", "פשיעה", "להשבת", "אבידה", "(דברים", "כב,", "ג)", "לכל", "אבדת", "אחיך", "לפריקה", "יליף", "חמור", "חמור", "משבת"]
def paragraph22 : List String := ["אמרי", "בכל", "כללא", "כל", "ריבויא", "איבעית", "אימא", "כל", "נמי", "כללא", "הוא", "מיהו", "האי", "כל", "דהכא", "ריבויא", "הוא", "מדהוה", "ליה", "למכתב", "ובהמתך", "כדכתיב", "בדברות", "הראשונות", "וכתב", "וכל", "בהמתך", "ש\"מ", "ריבויא"]
def paragraph23 : List String := ["השתא", "דאמרת", "כל", "ריבויא", "הוא", "בהמתך", "דדברות", "הראשונות", "ושור", "וחמור", "דדברות", "האחרונות", "ל\"ל"]
def context54bp19 : List String := ["וכל", "היכא", "דכתב", "רחמנא", "כל", "ריבויא", "הוא", "והא", "גבי", "מעשר", "דכתיב", "כל", "וקא", "דרשינן", "ליה", "בכלל", "ופרט"]
def context54bp24 : List String := ["אמרי", "שור", "לאגמורי", "שור", "שור", "לחסימה"]
def context54bp25 : List String := ["חמור", "לאגמורי", "חמור", "חמור", "לפריקה"]
def context54bp26 : List String := ["בהמתך", "לאגמורי", "בהמתך", "בהמתך", "לכלאים"]
def words : List String := paragraph9 ++ paragraph22 ++ paragraph23

inductive Rule where
  | double | lost | unloading
  deriving DecidableEq
def viaAnalogy : Rule → Bool
  | .unloading => true
  | _ => false
def inclusion (prefixed addedWord : Bool) := !prefixed || addedWord

theorem routes (r : Rule) :
    ((context54bp25.drop 0).take 5 = ["חמור", "לאגמורי", "חמור", "חמור", "לפריקה"] ∧
     (words.drop 6).take 4 = ["על", "כל", "דבר", "פשע"] ∧
     (words.drop 19).take 3 = ["לכל", "אבדת", "אחיך"] ∧
     (words.drop 22).take 5 = ["לפריקה", "יליף", "חמור", "חמור", "משבת"]) ∧
    (viaAnalogy r = true ↔ r = .unloading) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem readings (pref added : Bool) :
    ((context54bp19.drop 7).take 5 = ["והא", "גבי", "מעשר", "דכתיב", "כל"] ∧
     (context54bp24.drop 1).take 5 = ["שור", "לאגמורי", "שור", "שור", "לחסימה"] ∧
     (context54bp25.drop 0).take 5 = ["חמור", "לאגמורי", "חמור", "חמור", "לפריקה"] ∧
     (context54bp26.drop 0).take 5 = ["בהמתך", "לאגמורי", "בהמתך", "בהמתך", "לכלאים"] ∧
     (words.drop 28).take 4 = ["בכל", "כללא", "כל", "ריבויא"] ∧
     (words.drop 39).take 5 = ["האי", "כל", "דהכא", "ריבויא", "הוא"] ∧
     (words.drop 64).take 5 = ["ושור", "וחמור", "דדברות", "האחרונות", "ל\"ל"]) ∧
    (inclusion false added = true ∧ inclusion pref true = true ∧ (inclusion pref added = false ↔ pref = true ∧ added = false)) := by
  refine ⟨by decide, ?_⟩
  cases pref <;> cases added <;> decide

end Talmud.BroadTermsAndTheDonkeyAnalogy
