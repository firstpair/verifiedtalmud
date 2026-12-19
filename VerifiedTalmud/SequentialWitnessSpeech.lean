import VerifiedTalmud.Catalog
/-! 30a:32–33. Rabbi Natan observes that even witnesses who appear together speak separately. On his model, with joint observation fixed, the hearing session adds no restriction. Under the construction continued at 30b:1, extend the joint-observation requirement to the hearing or decline that analogy. The readings diverge only for one event heard in separate sessions. -/
namespace Talmud.SequentialWitnessSpeech
open Catalog

def paragraph32 : List String := ["ואידך", "אטו", "כי", "אתו", "בהדי", "הדדי", "בחד", "פומא", "קא", "מסהדי", "אלא", "מצרפינן", "להו", "הכא", "נמי", "ליצרפינהו"]
def paragraph33 : List String := ["ואיבעית", "אימא", "קרא", "(ויקרא", "ה,", "א)", "אם", "לא", "יגיד", "ונשא", "עונו"]

def words : List String := paragraph32 ++ paragraph33
def context30ap30 : List String := ["ואין", "עדותן", "מתקיימת", "בב\"ד", "עד", "שיעידו", "שניהן", "כאחד", "ר'", "נתן", "אומר", "שומעין", "דבריו", "של", "זה", "היום", "וכשיבא", "חבירו", "למחר", "שומעין", "דבריו", "במאי", "קמיפלגי", "איבעית", "אימא", "סברא", "איבעית", "אימא", "קרא"]
def context30bp1 : List String := ["ודכולי", "עלמא", "כרבנן", "דפליגי", "עליה", "דרבי", "יהושע", "בן", "קרחה", "והכא", "באקושי", "הגדה", "לראיה", "קא", "מיפלגי", "מר", "סבר", "מקשינן", "הגדה", "לראיה", "ומר", "סבר", "לא", "מקשינן"]
def combined (analogize sameEvent sameSession : Bool) :=
  sameEvent && (!analogize || sameSession)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((context30ap30.drop 8).take 3 = ["ר'", "נתן", "אומר"]) else
  false

theorem textualCase (session : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 6).take 4 = ["בחד", "פומא", "קא", "מסהדי"] ∧
     (words.drop 13).take 3 = ["הכא", "נמי", "ליצרפינהו"]) ∧
    (((context30bp1.drop 9).take 6 = ["והכא", "באקושי", "הגדה", "לראיה", "קא", "מיפלגי"]) ∧ (combined false true session = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases session <;> decide

theorem consequence (event session : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 16).take 3 = ["ואיבעית", "אימא", "קרא"] ∧
     (words.drop 22).take 5 = ["אם", "לא", "יגיד", "ונשא", "עונו"]) ∧
    (((context30bp1.drop 9).take 6 = ["והכא", "באקושי", "הגדה", "לראיה", "קא", "מיפלגי"]) ∧ (combined false event session ≠ combined true event session ↔ event = true ∧ session = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases event <;> cases session <;> decide

end Talmud.SequentialWitnessSpeech
