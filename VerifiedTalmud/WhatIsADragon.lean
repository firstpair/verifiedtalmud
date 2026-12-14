import VerifiedTalmud.Catalog
/-! 3:3:2. The first flag says the image is of a serpent; the second that spikes come out of its neck. The baraita is attributed to Rebbi Simeon ben Azzai in a corrected reading, so the speaker is not modeled. Without spikes it is permitted. -/
namespace Talmud.WhatIsADragon
open Catalog

def words : List String := ["הלכה:", "הַמּוֹצֵא", "כֵלִים", "כול׳.", "לֹא", "שָׁנוּ", "אֶלָּא", "כֵלִים", "שֶׁעֲלֵיהֶם", "צוּרַת", "הַחַמָּה", "וְצוּרַת", "הַלְּבָנָה.", "הָא", "שְׁאָר", "כָּל", "הַמַּזָּלוֹת", "לֹא.", "לֹא", "שָׁנוּ", "אֶלָּא", "דְּרָקוֹן.", "הָא", "כָל", "הַנְּחָשִׁים", "לֹא.", "אֵי", "זֶהוּ", "דְּרָקוֹן.", "כָּל", "שֶׁצִּיצִין", "יוֹצְאִין", "בְּצַוָּארוֹ.", "וְתַנֵּי", "כֵן.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "(אֶלְעָזָר)", "[עַזַּאי]", "אוֹמֵר.", "אֵי", "זֶהוּ", "דְּרָקוֹן.", "כָּל", "שֶׁצִּיצִין", "יוֹצְאִין", "מִצַוָּארוֹ.", "הֶחָלָק", "מוּתָּר.", "הַמּוֹצֵא", "דְרָקוֹן", "עָשׂוּי", "כְמִין", "רָחוּשׁ", "אֲסוּרָה.", "רָחוּשׂ", "וְעָלָיו", "דְּרָקוֹן.", "נוֹטֵל", "אֶת", "הָרָחוּשׁ", "וּמַשְׁלִיךְ", "אֶת", "הַדְּרָקוֹן."]

abbrev isDragon (serpentForm spikesOnNeck : Bool) := serpentForm && spikesOnNeck

theorem textualCase (s : Bool) :
    ((words.drop 26).take 7 = ["אֵי", "זֶהוּ", "דְּרָקוֹן.", "כָּל", "שֶׁצִּיצִין", "יוֹצְאִין", "בְּצַוָּארוֹ."]) ∧
    (isDragon true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 48).take 2 = ["הֶחָלָק", "מוּתָּר."]) ∧
    (isDragon true false = false ∧ isDragon false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhatIsADragon
