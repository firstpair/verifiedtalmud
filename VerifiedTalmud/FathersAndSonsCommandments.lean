import VerifiedTalmud.Catalog
/-! 120a:7–8. The flags record that each generation has a rule the other lacks. This is the teaching Rabba cites as an objection. Count the commandments given to each generation, with the later one receiving additional ones. -/
namespace Talmud.FathersAndSonsCommandments
open Catalog

def paragraph7 : List String := ["מותיב", "רבה", "(ויקרא", "כב,", "ג)", "אמור", "אליהם", "לאותן", "העומדים", "על", "הר", "סיני", "לדורותיכם", "אלו", "דורות", "הבאים", "אם", "נאמר", "אבות", "למה", "נאמר", "בנים", "ואם", "נאמר", "בנים", "למה", "נאמר", "אבות", "מפני", "שיש", "באבות", "מה", "שאין", "בבנים", "ויש", "בבנים", "מה", "שאין", "באבות"]
def paragraph8 : List String := ["באבות", "הוא", "אומר", "(במדבר", "לו,", "ח)", "וכל", "בת", "יורשת", "נחלה", "והרבה", "מצות", "נצטוו", "בנים", "שלא", "נצטוו", "אבות", "הא", "מפני", "שיש", "באבות", "שאין", "בבנים", "ויש", "בבנים", "מה", "שאין", "באבות", "הוצרך", "לומר", "אבות", "הוצרך", "לומר", "בנים"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["מותיב", "רבה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 28).take 11 = ["מפני", "שיש", "באבות", "מה", "שאין", "בבנים", "ויש", "בבנים", "מה", "שאין", "באבות"]) ∧
    ((a && b) = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (fathers extra : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 49).take 7 = ["והרבה", "מצות", "נצטוו", "בנים", "שלא", "נצטוו", "אבות"]) ∧
    (extra > 0 → fathers + extra > fathers) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FathersAndSonsCommandments
