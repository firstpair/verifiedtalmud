import VerifiedTalmud.Catalog
/-! 84a:3–4. The first flag marks libations brought with an animal offering, the second that they are brought on the next day. A man may donate libations on their own any day. Libations that came with an animal offering but are brought the next day; they might have seemed like libations brought on their own. -/
namespace Talmud.LibationsBroughtTheNextDay
open Catalog

def paragraph3 : List String := ["פשיטא", "מנחה", "הבאה", "בפני", "עצמה", "איצטריכא", "ליה", "וכדרבא", "דאמר", "רבא", "מתנדב", "אדם", "מנחת", "נסכים", "בכל", "יום"]
def paragraph4 : List String := ["ונשמעינן", "כדרבא", "נסכים", "הבאים", "עם", "הזבח", "איצטריכא", "ליה", "דקא", "מקרב", "להו", "למחר", "וליומא", "חרא"]

def words : List String := paragraph3 ++ paragraph4
abbrev standalone (withAnimal broughtNextDay : Bool) : Bool := !withAnimal || broughtNextDay

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 4 = ["וכדרבא", "דאמר", "רבא", "מתנדב"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 6 = ["מתנדב", "אדם", "מנחת", "נסכים", "בכל", "יום"]) ∧
    (standalone false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (w n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 4 = ["דקא", "מקרב", "להו", "למחר"]) ∧
    (standalone true true = true ∧ standalone true false = false ∧ (standalone w n = false ↔ w = true ∧ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases n <;> decide

end Talmud.LibationsBroughtTheNextDay
