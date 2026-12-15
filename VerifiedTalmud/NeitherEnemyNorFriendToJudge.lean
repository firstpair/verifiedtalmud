import VerifiedTalmud.Catalog
/-! 29a:6–8. “He was not his enemy” — such a man may testify; “nor sought his harm” — such may judge. An enemy is disqualified. The first flag marks an enemy; the second a friend. Read the verse as “neither his enemy nor his friend may testify”: a friend is disqualified too, by reasoning, and one who is neither is fit. -/
namespace Talmud.NeitherEnemyNorFriendToJudge
open Catalog

def paragraph6 : List String := ["השונא", "כל", "שלא", "דבר", "כו':", "ת\"ר", "(במדבר", "לה,", "כג)", "והוא", "לא", "אויב", "לו", "יעידנו", "(במדבר", "לה,", "כג)", "ולא", "מבקש", "רעתו", "ידיננו"]
def paragraph7 : List String := ["אשכחן", "שונא", "אוהב", "מנלן"]
def paragraph8 : List String := ["קרי", "ביה", "הכי", "והוא", "לא", "אויב", "לו", "ולא", "אוהב", "לו", "יעידנו", "ולא", "מבקש", "רעתו", "ולא", "טובתו", "ידיננו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev disqualified (enemy friend : Bool) := enemy || friend

theorem textualCase (f : Bool) :
    ((words.drop 9).take 5 = ["והוא", "לא", "אויב", "לו", "יעידנו"]) ∧
    (disqualified true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    ((words.drop 32).take 4 = ["ולא", "אוהב", "לו", "יעידנו"]) ∧
    (disqualified e true = true ∧ disqualified false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NeitherEnemyNorFriendToJudge
