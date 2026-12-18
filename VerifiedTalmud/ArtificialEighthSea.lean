import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ArtificialEighthSea
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 12:3:16.
MODELING: Restrict the list to the seven named waters and the objection from Homs. Treat the imperial creation of a lake as the proposed reason to exclude one artificial addition. No geographic identification is needed. -/

def counted (p : Person) (oldCount : Nat) (proposed : Nat) (artificial : Nat) (extra : Nat) := p=«diocletian» ∧ oldCount=7 ∧ proposed=oldCount+extra ∧ artificial≤extra

def attribution16 : List String := ["שִׁבְעָה", "יַמִּים", "הֵן", "סוֹבְבִין", "אֶרֶץ", "יִשְׂרָאֵל.", "יַמָּא", "רַבָּא.", "יַמָּא", "דְטִבֵּרִיָא.", "יַמָּא", "דְכוכבו.", "יַמָּא", "דְמִילְחָא", "יַמָּא", "דְחִילָתָא.", "יַמָּא", "דְשִׁילְחָת.", "יַמָּא", "דְאַיפַּמֵּיָיא.", "וְיהָא", "אִיכָּא", "יַמָּא", "דְחָמְץ.", "דִּיֹּקְלֵיטִיָּנוּס", "הִקְוָוה", "נְהָרוֹת", "וַעֲשָׂאוֹ.", "כְּתִיב", "וְנִּשְׁקָפָה", "עַל", "פְּנֵי", "הַיְּשִׁימוֹן.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "כָּל", "מִי", "שֶׁהוּא", "עוֹלֶה", "לְהַר", "הַיְשִׁימוֹן", "וְרָאָה", "כְמִין", "כְּבָרָה", "קְטָנָה", "בְּיַם", "טִיבֵּרִיָא", "זוֹ", "הִיא", "בְּאֵרָהּ", "שֶׁל", "מִרְיָם.", "אָמַר", "רִבִּי", "יוֹחָנָן", "בַּר", "מָרָה.", "שַׁעֲרִינְהוּ", "רַבָּנִן", "וְהָא", "הִיא", "מְכוּוָּנָא", "כָּל", "קֳבֵל", "תַּרְעָא", "מְצִיעֲתָא", "דִכְנִישְׁתָּא", "עֲתִיקְתָא", "דְּים", "דוטגין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((attribution16.drop 34).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא."]) else
  if p = «miriam» then decide ((attribution16.drop 54).take 1 = ["מִרְיָם."]) else
  if p = «yohanan-bar-mara» then decide ((attribution16.drop 56).take 4 = ["רִבִּי", "יוֹחָנָן", "בַּר", "מָרָה."]) else
  false

theorem reconciliationCriterion (oldCount : Nat) (proposed : Nat) (artificial : Nat) (extra : Nat) : (participant «rabbi-chiyya-b-abba» = true ∧
     participant «miriam» = true ∧
     participant «yohanan-bar-mara» = true) ∧
    (counted «diocletian» oldCount proposed artificial extra → (proposed-artificial=7 ↔ artificial=extra)) := by
  refine ⟨by decide, ?_⟩
  unfold counted at *
  grind

theorem oneLakeCannotCoverTwoObjections (oldCount : Nat) (proposed : Nat) (artificial : Nat) (extra : Nat) : (participant «rabbi-chiyya-b-abba» = true ∧
     participant «miriam» = true ∧
     participant «yohanan-bar-mara» = true) ∧
    (counted «diocletian» oldCount proposed artificial extra → artificial=1 → (7<proposed-artificial ↔ 2≤extra)) := by
  refine ⟨by decide, ?_⟩
  unfold counted at *
  grind

end Talmud.ArtificialEighthSea
