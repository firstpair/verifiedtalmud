import VerifiedTalmud.Catalog
/-! 27a:2–3. The first flag says the pot is boiling at twilight, the second that one eats from it at night. Ordinary pots boil at twilight and are eaten that night, so boiling food is not set aside. The first flag says the food’s completion is in the hands of Heaven, the second that it was set aside meanwhile. Food finished by human hands raises no question; only completion by Heaven does. -/
namespace Talmud.BeansCookedByHumanHands
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "אביי", "ולטעמיך", "תקשי", "לך", "קדרות", "דעלמא", "דהא", "סתם", "קדרות", "דעלמא", "בין", "השמשות", "רותחות", "הן", "ולאורתא", "אכלינן", "מינייהו"]
def paragraph3 : List String := ["אלא", "גמרו", "בידי", "אדם", "לא", "קא", "מבעיא", "לן", "כי", "קא", "מבעיא", "לן", "גמרו", "בידי", "שמים"]

def words : List String := paragraph2 ++ paragraph3
abbrev muktzeAtDusk (boiling eatenAtNight : Bool) : Bool := boiling && !eatenAtNight
abbrev inDoubt (byHeaven setAside : Bool) : Bool := byHeaven && setAside

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 10 = ["סתם", "קדרות", "דעלמא", "בין", "השמשות", "רותחות", "הן", "ולאורתא", "אכלינן", "מינייהו"]) ∧
    (muktzeAtDusk true true = false ∧ muktzeAtDusk true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 20).take 14 = ["גמרו", "בידי", "אדם", "לא", "קא", "מבעיא", "לן", "כי", "קא", "מבעיא", "לן", "גמרו", "בידי", "שמים"]) ∧
    (inDoubt false s = false ∧ inDoubt true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BeansCookedByHumanHands
