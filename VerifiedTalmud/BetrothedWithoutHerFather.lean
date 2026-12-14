import VerifiedTalmud.Catalog
/-! 44b:10–13. The first flag marks a minor who accepted betrothal herself, the second that she is like an orphan in her father’s lifetime. Ulla: without her father the betrothal is void, so she needs not even refusal. With the flags as above: Rav Kahana (left unnamed, as the catalog has not split the people of that name) objects and answers: the mishna speaks of a girl who became like an orphan in her father’s lifetime, whose own betrothal needs refusal. -/
namespace Talmud.BetrothedWithoutHerFather
open Catalog

def paragraph10 : List String := ["עולא", "אמר", "אפילו", "מיאון", "אינה", "צריכה", "אע\"ג", "דשידכו", "מאן", "דמתני", "הא", "לא", "מתני", "הא", "איכא", "דאמרי", "אמר", "עולא", "קטנה", "שנתקדשה", "שלא", "לדעת", "אביה", "אפילו", "מיאון", "אינה", "צריכה"]
def paragraph11 : List String := ["מתיב", "רב", "כהנא", "וכולן", "אם", "מתו", "או", "מיאנו", "או", "נתגרשו", "או", "שנמצאו", "איילונית", "צרותיהן", "מותרות"]
def paragraph12 : List String := ["דקדשה", "מאן", "אילימא", "דקדשה", "אביה", "במיאון", "סגי", "לה", "גט", "מעליא", "בעיא", "אלא", "לאו", "דקדשה", "איהי", "נפשה", "וקתני", "דבעיא", "מיאון"]
def paragraph13 : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "כגון", "שנעשה", "לה", "מעשה", "יתומה", "בחיי", "האב"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev betrothalValid (selfBetrothed orphanLike : Bool) := !selfBetrothed || orphanLike

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["עולא", "אמר", "אפילו"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 18).take 5 = ["קטנה", "שנתקדשה", "שלא", "לדעת", "אביה"]) ∧
    (betrothalValid true false = false ∧ betrothalValid false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 67).take 7 = ["כגון", "שנעשה", "לה", "מעשה", "יתומה", "בחיי", "האב"]) ∧
    (betrothalValid true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothedWithoutHerFather
