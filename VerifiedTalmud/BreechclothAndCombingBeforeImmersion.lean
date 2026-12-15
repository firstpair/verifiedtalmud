import VerifiedTalmud.Catalog
/-! 82a:13–14. The first flag marks a rule already required by Torah law, the second that it appears in the list of Ezra’s ordinances. The breechcloth was instituted for modesty and is not Torah law, so its being listed makes it a new ordinance. The flags are as before. Combing before immersion is required by Torah law, so on the Gemara’s objection Ezra could not have instituted it as a new rule, whatever the list says. -/
namespace Talmud.BreechclothAndCombingBeforeImmersion
open Catalog

def paragraph13 : List String := ["ושתהא", "אשה", "חוגרת", "בסינר", "משום", "צניעותא:"]
def paragraph14 : List String := ["ושתהא", "אשה", "חופפת", "וטובלת", "דאורייתא", "היא"]

def words : List String := paragraph13 ++ paragraph14
abbrev newOrdinance (torahLaw listedForEzra : Bool) : Bool := listedForEzra && !torahLaw

theorem textualCase (l : Bool) :
    ((words.drop 0).take 5 = ["ושתהא", "אשה", "חוגרת", "בסינר", "משום"]) ∧
    (newOrdinance false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 6).take 6 = ["ושתהא", "אשה", "חופפת", "וטובלת", "דאורייתא", "היא"]) ∧
    (newOrdinance true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BreechclothAndCombingBeforeImmersion
