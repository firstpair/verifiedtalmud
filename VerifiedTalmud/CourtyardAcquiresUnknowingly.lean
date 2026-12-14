import VerifiedTalmud.Catalog
/-! 102a:6–8. Rabbi Yosei, son of Rabbi Ḥanina, rules that a courtyard acquires for its owner even without his knowledge; in the model the owner’s knowledge has no effect on a secured courtyard. The baraita speaks of a courtyard that is not secured, which does not acquire for its owner whether or not he knows; the first flag marks a secured courtyard. -/
namespace Talmud.CourtyardAcquiresUnknowingly
open Catalog

def paragraph6 : List String := ["מסייע", "ליה", "לר'", "יוסי", "ברבי", "חנינא", "דא\"ר", "יוסי", "ברבי", "חנינא", "חצרו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו"]
def paragraph7 : List String := ["מיתיבי", "אם", "אמר", "כל", "מציאות", "שיבאו", "לתוכו", "היום", "תקנה", "לי", "חצרי", "לא", "אמר", "כלום", "ואם", "איתא", "להא", "דא\"ר", "יוסי", "בר'", "חנינא", "חצרו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו", "אמאי", "לא", "אמר", "כלום"]
def paragraph8 : List String := ["הכא", "במאי", "עסקינן", "בחצר", "שאינה", "משתמרת"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev courtyardAcquires (secured ownerKnows : Bool) : Bool := secured

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 3).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (s k : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 10).take 7 = ["חצרו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו"]) ∧
    (courtyardAcquires s true = courtyardAcquires s false ∧ courtyardAcquires true k = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

theorem consequence (s k : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 49).take 6 = ["הכא", "במאי", "עסקינן", "בחצר", "שאינה", "משתמרת"]) ∧
    (courtyardAcquires false k = false ∧ (courtyardAcquires s k = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

end Talmud.CourtyardAcquiresUnknowingly
