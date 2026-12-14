import VerifiedTalmud.Catalog
/-! 7:3:9. The first flag marks fruit eaten in youth, the second that the world changed during his life. The poorest fruit of his youth was better than peaches in his old age. The flag marks a change within his own days, the number the years between youth and old age. The world changed in his days, so the decline shows over a lifetime. -/
namespace Talmud.ChildhoodSifsufBetterThanPeaches
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "יָפֶה", "סִיפְסוּף", "שֶׁאָכַלְנוּ", "בְיַלְדּוּתֵינוּ", "מִפֶּרְסִקִין", "שֶׁאָכַלְנוּ", "בְּזִקְנוֹתֵינוּ", "דִּבְיוֹמוֹי", "אִישְׁתַּנֵּי", "עָלְמָא."]

abbrev betterInYouth (eatenInYouth worldChanged : Bool) := eatenInYouth && worldChanged
abbrev declined (inHisDays : Bool) (yearsPassed : Nat) : Bool := inHisDays && 0 < yearsPassed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (c y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["יָפֶה", "סִיפְסוּף", "שֶׁאָכַלְנוּ", "בְיַלְדּוּתֵינוּ", "מִפֶּרְסִקִין", "שֶׁאָכַלְנוּ", "בְּזִקְנוֹתֵינוּ"]) ∧
    (betterInYouth true true = true ∧ betterInYouth false c = false ∧ betterInYouth y false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 2 = ["דִּבְיוֹמוֹי", "אִישְׁתַּנֵּי"]) ∧
    (declined true 50 = true ∧ declined false 50 = false ∧ declined true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChildhoodSifsufBetterThanPeaches
