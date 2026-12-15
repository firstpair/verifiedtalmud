import VerifiedTalmud.Catalog
/-! 2:2:6. Use resin as the stated sufficient ground in Shimon ben Elazar’s teaching, leaving other possible grounds independent. Test dependence on the stated reason without inferring permission for every other substance. -/
namespace Talmud.BalsamAsResinForLighting
open Catalog

def words : List String := ["תַּנֵּי.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "אֵין", "מַדְלִיקִין", "צוֹרִי", "מִפְּנֵי", "שֶׁהוּא", "שְׂרָף."]

abbrev excluded (resin otherGround : Bool) := resin || otherGround

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 1).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 1).take 11 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "אֵין", "מַדְלִיקִין", "צוֹרִי", "מִפְּנֵי", "שֶׁהוּא", "שְׂרָף."]) ∧
    (excluded true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 9).take 3 = ["מִפְּנֵי", "שֶׁהוּא", "שְׂרָף."]) ∧
    (excluded true g ≠ excluded false g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BalsamAsResinForLighting
