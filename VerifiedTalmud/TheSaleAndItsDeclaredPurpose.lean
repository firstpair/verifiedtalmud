import VerifiedTalmud.Catalog
/-! 97a:15. The discussion allows distinct explanations for the examples of Rav Pappa and Rav Naḥman. A voluntary return or an error already present at sale can produce the same outcome, so the outcome alone cannot isolate this rule. Restrict this to the stated sale for a particular need. When that need fails, the conclusion supplies reversal even without voluntary accommodation or prior mistake. -/
namespace Talmud.TheSaleAndItsDeclaredPurpose
open Catalog

def words : List String := ["והלכתא", "זבין", "ולא", "איצטריכו", "ליה", "זוזי", "הדרי", "זביני:"]
def context97ap11 : List String := ["תא", "שמע", "דההוא", "גברא", "דזבין", "ארעא", "לרב", "פפא", "דאצטריכו", "ליה", "זוזי", "למיזבן", "תורי", "לסוף", "לא", "איצטריכו", "ליה", "ואהדריה", "ניהליה", "רב", "פפא", "לארעיה", "רב", "פפא", "לפנים", "משורת", "הדין", "הוא", "דעבד"]
def context97ap12 : List String := ["ת\"ש", "דההוא", "בצורתא", "דהוה", "בנהרדעא", "זבנינהו", "כולי", "עלמא", "לאפדנייהו", "לסוף", "אתו", "חיטי", "אמר", "להו", "רב", "נחמן", "דינא", "הוא", "דהדרי", "אפדני", "למרייהו"]
def context97ap10 : List String := ["איבעיא", "להו", "זבין", "ולא", "איצטריכו", "ליה", "זוזי", "הדרי", "זביני", "או", "לא", "הדרי", "זביני"]
def context97ap13 : List String := ["התם", "נמי", "זביני", "בטעות", "הוו", "דאיגלאי", "מילתא", "דארבא", "בעקולי", "הוה", "קיימא"]


def restored (purposeGone error courtesy : Bool) :=
  purposeGone || error || courtesy

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context97ap11.drop 6).take 2 = ["לרב", "פפא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context97ap12.drop 14).take 2 = ["רב", "נחמן"]) else
  false

theorem evidence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context97ap11.drop 24).take 5 = ["לפנים", "משורת", "הדין", "הוא", "דעבד"] ∧
     (context97ap13.drop 2).take 3 = ["זביני", "בטעות", "הוו"] ∧
     (words.drop 1).take 5 = ["זבין", "ולא", "איצטריכו", "ליה", "זוזי"]) ∧
    (restored p false true = restored p true false ∧ restored false true false = restored true false false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem conclusion (e c : Bool) :
    ((context97ap10.drop 2).take 11 = ["זבין", "ולא", "איצטריכו", "ליה", "זוזי", "הדרי", "זביני", "או", "לא", "הדרי", "זביני"] ∧
     (words.drop 0).take 8 = ["והלכתא", "זבין", "ולא", "איצטריכו", "ליה", "זוזי", "הדרי", "זביני:"]) ∧
    (restored true e c ≠ restored false e c ↔ e = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

end Talmud.TheSaleAndItsDeclaredPurpose
