import VerifiedTalmud.Catalog
/-! 20b:3–4. The first flag marks that the first vower was released, the second that this person was released himself. If the first is released all are released; if only the last is released, the others remain bound. The first flag marks the wife’s vow, the second that the husband nullified it. He nullifies hers, and his own stands. -/
namespace Talmud.ReleasedFirstReleasesAll
open Catalog

def paragraph3 : List String := ["מתני׳", "מי", "שאמר", "הריני", "נזיר", "ושמע", "חבירו", "ואמר", "ואני", "ואני", "כולם", "נזירים", "הותר", "הראשון", "הותרו", "כולן", "הותר", "האחרון", "האחרון", "מותר", "וכולם", "אסורין", "אמר", "הריני", "נזיר", "ושמע", "חבירו", "ואמר", "פי", "כפיו", "ושערי", "כשערו", "ה\"ז", "נזיר"]
def paragraph4 : List String := ["הריני", "נזיר", "ושמעה", "אשתו", "ואמרה", "ואני", "מיפר", "את", "שלה", "ושלו", "קיים", "הריני", "נזירה", "ושמע", "בעלה", "ואמר", "ואני", "אינו", "יכול", "להפר", "הריני", "נזיר", "ואת", "ואמרה", "אמן", "מיפר", "את", "שלה", "ושלו", "קיים", "הריני", "נזירה", "ואתה", "ואמר", "אמן", "אינו", "יכול", "להפר:"]

def words : List String := paragraph3 ++ paragraph4
abbrev stillNazir (firstReleased selfReleased : Bool) : Bool := !firstReleased && !selfReleased
abbrev vowStands (isWife husbandNullified : Bool) : Bool := !(isWife && husbandNullified)

theorem textualCase (s : Bool) :
    ((words.drop 12).take 4 = ["הותר", "הראשון", "הותרו", "כולן"]) ∧
    (stillNazir true s = false ∧ stillNazir false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    ((words.drop 40).take 5 = ["מיפר", "את", "שלה", "ושלו", "קיים"]) ∧
    (vowStands false n = true ∧ vowStands true true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ReleasedFirstReleasesAll
