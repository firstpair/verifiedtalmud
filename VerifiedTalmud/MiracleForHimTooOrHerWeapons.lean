import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 115a:2–3. The first flag marks a report of smoke or fire, the second of an attack by gentiles or bandits. In the fire case one tells her: just as a miracle happened for you, it may have happened for him. The flags are as before. Bandits kill the man but spare the woman, whose “weapons are upon her”, so her survival says nothing about his; the Gemara cites this from Rav Idi. -/
namespace Talmud.MiracleForHimTooOrHerWeapons
open Catalog

def paragraph2 : List String := ["ת\"ש", "עישינו", "עלינו", "בית", "עישינו", "עלינו", "מערה", "הוא", "מת", "ואני", "נצלתי", "אינה", "נאמנת", "שאני", "התם", "דאמר", "לה", "כי", "היכי", "דלדידך", "איתרחיש", "ניסא", "לדידיה", "נמי", "איתרחיש", "ניסא"]
def paragraph3 : List String := ["ת\"ש", "נפלו", "עלינו", "עובדי", "כוכבים", "נפלו", "עלינו", "ליסטים", "הוא", "מת", "ונצלתי", "נאמנת", "התם", "כדרב", "אידי", "דא\"ר", "אידי", "אשה", "כלי", "זיינה", "עליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev believedHeDied (smoke bandits : Bool) : Bool := !smoke && bandits


def participant (p : Person) : Bool :=
  if p = «rav-idi-yevamot-115a» then decide ((paragraph3.drop 13).take 2 = ["כדרב", "אידי"]) else
  false

theorem textualCase (b : Bool) :
    (participant «rav-idi-yevamot-115a» = true) ∧
    (((words.drop 17).take 5 = ["כי", "היכי", "דלדידך", "איתרחיש", "ניסא"]) ∧
    (believedHeDied true b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (participant «rav-idi-yevamot-115a» = true) ∧
    (((words.drop 43).take 4 = ["אשה", "כלי", "זיינה", "עליה"]) ∧
    (believedHeDied false b = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MiracleForHimTooOrHerWeapons
