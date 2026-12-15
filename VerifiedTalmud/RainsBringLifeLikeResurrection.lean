import VerifiedTalmud.Catalog
/-! 1:1:4. The first flag marks the resurrection, the second rain; each brings life to the world. After two days, on the third day. Rebbi Ḥiyya bar Abba (JT רבי חייה בר בא) is rabbi-chiyya-b-abba. -/
namespace Talmud.RainsBringLifeLikeResurrection
open Catalog

def words : List String := ["כְּשֵׁם", "שֶׁתְּחִיַית", "הַמֵּתִים", "חַיִים", "לְעוֹלָם.", "כָּךְ", "יְרִידַת", "גְּשָׁמִים", "חַיִים", "לְעוֹלָם.", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "שָׁמַע", "לָהּ", "מִן", "הָדָא.", "יְחַיֵינוּ", "מִיּוֹמָיִים", "בַּיּוֹם", "הַשְּׁלִישִׁי", "יְקִימֵנוּ", "וְנִחְיֶה", "לְפָנָיו.", "וְנֵדְעָה", "נִרְדְּפָה", "לָדַעַת", "אֶת", "יְי", "כְּשַׁחַר", "נָכוֹן", "מֹצָאוֹ."]

abbrev bringsLife (resurrection rain : Bool) : Bool := resurrection || rain
abbrev raisedOnDay (afterDays : Nat) : Nat := afterDays + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 11).take 3 = ["חִיָיה", "בַּר", "בָּא"]) else
  false

theorem textualCase (r g : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 0).take 4 = ["כְּשֵׁם", "שֶׁתְּחִיַית", "הַמֵּתִים", "חַיִים"]) ∧
    (bringsLife r true = true ∧ bringsLife true g = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 18).take 5 = ["יְחַיֵינוּ", "מִיּוֹמָיִים", "בַּיּוֹם", "הַשְּׁלִישִׁי", "יְקִימֵנוּ"]) ∧
    (raisedOnDay 2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RainsBringLifeLikeResurrection
