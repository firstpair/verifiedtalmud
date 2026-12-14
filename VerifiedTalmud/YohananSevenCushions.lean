import VerifiedTalmud.Catalog
/-! 117a:24. Rabbi Yoḥanan sat on seven cushions and one was pulled away after an unanswered difficulty. One cushion is removed at a time until none remain. -/
namespace Talmud.YohananSevenCushions
open Catalog

def words : List String := ["ר'", "יוחנן", "הוה", "יתיב", "אשבע", "בסתרקי", "שלפי", "ליה", "חדא", "בסתרקא", "מתותיה", "אמר", "שמעתתא", "ואקשי", "ליה", "עד", "דשלפי", "ליה", "כולהו", "בסתרקי", "מתותיה", "עד", "דיתיב", "על", "ארעא", "רבי", "יוחנן", "גברא", "סבא", "הוה", "ומסרחי", "גביניה", "אמר", "להו", "דלו", "לי", "עיני", "ואחזייה", "דלו", "ליה", "במכחלתא", "דכספא"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 9 = ["הוה", "יתיב", "אשבע", "בסתרקי", "שלפי", "ליה", "חדא", "בסתרקא", "מתותיה"]) ∧
    (c = 7 → c - 1 = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c r : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 10 = ["עד", "דשלפי", "ליה", "כולהו", "בסתרקי", "מתותיה", "עד", "דיתיב", "על", "ארעא"]) ∧
    (c = 7 → r = 7 → c - r = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YohananSevenCushions
