import VerifiedTalmud.Catalog
/-! 3:4:13–14. The first flag says he climbed by the crown, the second that the crown was turned inward. Climbing by the stem, the stem has received him and he counts as inside; by the crown, only if the crown was turned inside. Rebbi Ḥinena, who says this, is left unnamed: several catalog entries share the spelling. The flag says the crown is outside. The House of Shammai count everything as inside; the baraita too says a crown turned inside makes all of it inside. -/
namespace Talmud.ClimbingByTheCrownOrTheStem
open Catalog

def paragraph13 : List String := ["אָמַר", "רִבִּי", "חִינְנָא", "וְהוּא", "שֶׁעָלָה", "דֶרֶךְ", "הַנּוֹף", "אֲבָל", "אִם", "עָלָה", "דֶרֶךְ", "הָעִיקָּר", "כְּבַר", "קְלָטוֹ", "הַעִיקָּר."]
def paragraph14 : List String := ["מַתְנִיתָא", "דְּבֵית", "שַׁמַּי", "דְּבֵית", "שַׁמַּי", "אוֹמְרִין", "הַכֹּל", "כְּלִפְנִים.", "תַּנֵּי", "הֶחֱזִיר", "אֶת", "הַנּוֹף", "מִבִּפְנִים", "כּוּלּוֹ", "כְּלִפְנִים.", "וְאִית", "בָּהֶן", "תַּנַּיָיא", "קַדְמִיָּא", "כְּבֵית", "שַׁמַּי."]

def words : List String := paragraph13 ++ paragraph14
abbrev countsInside (viaCrown crownTurnedInside : Bool) : Bool := !viaCrown || crownTurnedInside
abbrev allInside (shammai crownTurnedInside : Bool) : Bool := shammai || crownTurnedInside

theorem textualCase (t : Bool) :
    ((words.drop 7).take 7 = ["אֲבָל", "אִם", "עָלָה", "דֶרֶךְ", "הָעִיקָּר", "כְּבַר", "קְלָטוֹ"]) ∧
    (countsInside false t = true ∧ countsInside true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    ((words.drop 24).take 5 = ["הֶחֱזִיר", "אֶת", "הַנּוֹף", "מִבִּפְנִים", "כּוּלּוֹ"]) ∧
    (allInside true c = true ∧ allInside false c = c ∧ countsInside true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ClimbingByTheCrownOrTheStem
