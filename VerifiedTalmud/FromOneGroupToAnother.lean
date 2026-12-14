import VerifiedTalmud.Catalog
/-! 19a:8–10. The first flag says the vessel is already fit for its present use, the second that the immersion is for a stricter use. One who wishes to use his jug for his winepress may immerse it on the Festival. A pure person moving to eat with another group may immerse; only a change of use from an already fit state is meant. -/
namespace Talmud.FromOneGroupToAnother
open Catalog

def paragraph8 : List String := ["ומטבילין", "מגב", "לגב:", "תנו", "רבנן", "כיצד", "מגב", "לגב", "הרוצה", "לעשות", "גתו", "על", "גב", "כדו"]
def paragraph9 : List String := ["וכדו", "על", "גב", "גתו", "עושה"]
def paragraph10 : List String := ["כיצד", "מחבורה", "לחבורה", "היה", "אוכל", "בחבורה", "זו", "ורוצה", "לאכול", "בחבורה", "אחרת", "הרשות", "בידו:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayImmerseOnFestival (alreadyFitForUse forStricterUse : Bool) : Bool := alreadyFitForUse && forStricterUse

theorem textualCase  :
    ((words.drop 5).take 9 = ["כיצד", "מגב", "לגב", "הרוצה", "לעשות", "גתו", "על", "גב", "כדו"]) ∧
    (mayImmerseOnFestival true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 22).take 10 = ["היה", "אוכל", "בחבורה", "זו", "ורוצה", "לאכול", "בחבורה", "אחרת", "הרשות", "בידו:"]) ∧
    (mayImmerseOnFestival a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FromOneGroupToAnother
