import VerifiedTalmud.Catalog
/-! 17a:12–14. The first flag marks a practice that seems to harm the enemy, the second that Rabbi Reuven argued it before them. They agreed that resting would impoverish the Jews. The flags mark the decrees against Shabbat, circumcision and separation during menstruation; each was annulled in turn, three in all. -/
namespace Talmud.ReuvenAgainstTheThreeDecrees
open Catalog

def paragraph12 : List String := ["הלך", "רבי", "ראובן", "בן", "איסטרובלי", "וסיפר", "קומי", "והלך", "וישב", "עמהם", "אמר", "להם", "מי", "שיש", "לו", "אויב", "יעני", "או", "יעשיר", "אמרו", "לו", "יעני", "אמר", "להם", "אם", "כן", "לא", "יעשו", "מלאכה", "בשבת", "כדי", "שיענו", "אמרו", "טבית", "אמר", "ליבטל", "ובטלוה"]
def paragraph13 : List String := ["חזר", "ואמר", "להם", "מי", "שיש", "לו", "אויב", "יכחיש", "או", "יבריא", "אמרו", "לו", "יכחיש", "אמר", "להם", "אם", "כן", "ימולו", "בניהם", "לשמונה", "ימים", "ויכחישו", "אמרו", "טבית", "אמר", "ובטלוה"]
def paragraph14 : List String := ["חזר", "ואמר", "להם", "מי", "שיש", "לו", "אויב", "ירבה", "או", "יתמעט", "אמרו", "לו", "יתמעט", "אם", "כן", "לא", "יבעלו", "נדות", "אמרו", "טבית", "אמר", "ובטלוה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev romansAllow (harmsEnemy reuvenArgued : Bool) : Bool := harmsEnemy && reuvenArgued
abbrev annulled (shabbat circumcision niddah : Bool) : Nat := (if shabbat then 1 else 0) + (if circumcision then 1 else 0) + (if niddah then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-reuven-b-itztrobeli» then decide ((words.drop 1).take 4 = ["רבי", "ראובן", "בן", "איסטרובלי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-reuven-b-itztrobeli» = true ∧
     (words.drop 26).take 6 = ["לא", "יעשו", "מלאכה", "בשבת", "כדי", "שיענו"]) ∧
    (romansAllow true true = true ∧ romansAllow h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-reuven-b-itztrobeli» = true ∧
     (words.drop 78).take 5 = ["לא", "יבעלו", "נדות", "אמרו", "טבית"]) ∧
    (annulled true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReuvenAgainstTheThreeDecrees
