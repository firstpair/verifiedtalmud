import VerifiedTalmud.Catalog
/-! 3a:5–6. Compare the three terms with their different introductory prefixes removed by comparing the last two terms separately. Contrast the actual collective wording with the suggested conditional. The question of scope is left open here. -/
namespace Talmud.TheScopeOfAndAllOfThem
open Catalog

def paragraph5 : List String := ["חוץ", "מחרש", "שוטה", "וקטן", "דאפילו", "דיעבד", "נמי", "לא", "שמא", "ישהו", "שמא", "ידרסו", "ושמא", "יחלידו"]
def paragraph6 : List String := ["וכולן", "ששחטו", "אהייא", "אילימא", "אחרש", "שוטה", "וקטן", "עלה", "קאי", "ואם", "שחטו", "מבעי", "ליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev exclusions := paragraph5.drop 1 |>.take 3
abbrev actual := paragraph6.take 2
abbrev expected := (paragraph6.drop 9).take 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["חוץ", "מחרש", "שוטה", "וקטן"] ∧
     (words.drop 17).take 4 = ["אילימא", "אחרש", "שוטה", "וקטן"]) ∧
    (exclusions = ["מחרש","שוטה","וקטן"] ∧ (paragraph6.drop 5).take 2 = exclusions.drop 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["וכולן", "ששחטו", "אהייא"] ∧
     (words.drop 23).take 4 = ["ואם", "שחטו", "מבעי", "ליה"]) ∧
    (actual = ["וכולן","ששחטו"] ∧ expected = ["ואם","שחטו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheScopeOfAndAllOfThem
