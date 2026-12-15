import VerifiedTalmud.Catalog
/-! 63a:17–18. The first flag marks that the lots were drawn, the second the goat for the Lord. After the lots he is liable only for the goat for the Lord, not for the one for Azazel. A bull, a lamb or a goat: three. -/
namespace Talmud.GoatsOfYomKippurSlaughteredOutside
open Catalog

def paragraph17 : List String := ["אמר", "מר", "משהגריל", "עליהן", "חייב", "על", "של", "שם", "ופטור", "על", "של", "עזאזל"]
def paragraph18 : List String := ["תנו", "רבנן", "(ויקרא", "יז,", "ג)", "איש", "איש", "מבית", "ישראל", "אשר", "ישחט", "שור", "או", "כשב", "או", "עז", "במחנה", "או", "אשר", "ישחט", "מחוץ", "למחנה", "ואל", "פתח", "אהל", "מועד", "לא", "הביאו", "להקריב", "קרבן", "לה'"]

def words : List String := paragraph17 ++ paragraph18
abbrev liableOutside (lotsDrawn forTheLord : Bool) : Bool := !lotsDrawn || forTheLord
abbrev animalsListed : Nat := 3

theorem textualCase (g : Bool) :
    ((words.drop 4).take 8 = ["חייב", "על", "של", "שם", "ופטור", "על", "של", "עזאזל"]) ∧
    (liableOutside true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (n : Nat) :
    ((words.drop 23).take 5 = ["שור", "או", "כשב", "או", "עז"]) ∧
    (n = animalsListed → n = 3) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

end Talmud.GoatsOfYomKippurSlaughteredOutside
