import VerifiedTalmud.Catalog
/-! 42b:1–2. The first flag marks one who has already stood trial, the second a payment that is a fine. Rabba says the baraita speaks of one who has not stood trial, so for a fine he is exempt; after trial he would be liable. The first flag marks that the first clause, which lists double and fourfold or fivefold payment, speaks after trial, the second that both clauses speak of the same stage. Since the first clause is after trial, the latter is too. -/
namespace Talmud.ConfessedBeforeTrialOrAfter
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "בשעמד", "בדין", "לא", "בשלא", "עמד", "בדין"]
def paragraph2 : List String := ["והא", "מדרישא", "בשעמד", "בדין", "סיפא", "נמי", "בשעמד", "בדין", "דקתני", "רישא", "אין", "לי", "אלא", "דברים", "שמשלמין", "עליהם", "את", "הקרן", "תשלומי", "כפל", "תשלומי", "ארבעה", "וחמשה", "והאונס", "והמפתה", "ומוציא", "שם", "רע", "מנין", "ת\"ל", "(ויקרא", "ה,", "כא)", "ומעלה", "מעל", "ריבה"]

def words : List String := paragraph1 ++ paragraph2
abbrev oathLiable (stoodTrial isFine : Bool) : Bool := stoodTrial || !isFine
abbrev latterLikeFirst (firstAfterTrial uniform : Bool) : Bool := firstAfterTrial && uniform

theorem textualCase (s : Bool) :
    ((words.drop 4).take 4 = ["לא", "בשלא", "עמד", "בדין"]) ∧
    (oathLiable s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (u : Bool) :
    ((words.drop 26).take 5 = ["תשלומי", "כפל", "תשלומי", "ארבעה", "וחמשה"]) ∧
    (latterLikeFirst true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ConfessedBeforeTrialOrAfter
