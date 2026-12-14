import VerifiedTalmud.Catalog
/-! 7:2:4. The first flag marks the Levites’ voice, the second the Holy One’s joining His voice to theirs; the verse’s “the voice of the Exalted” implies both. Levels: 0 low, 1 moderate, 2 loud. Rebbi Isaac: neither low nor loud, but moderate. The JT Rebbi Isaac is linked to rabbi-yitzhak. -/
namespace Talmud.TheLevitesModerateVoice
open Catalog

def words : List String := ["כְּתִיב", "וְעָנוּ", "הַלְוִיִּם", "וְאָמְרוּ", "אֶל", "כָּל", "אִישׁ", "יִשְׂרָאֵל", "קוֹל", "רָם.", "בְּקוֹלוֹ", "שֶׁלָּרָם.", "מְלַמֵּד", "שֶׁשִׁיתֵּף", "הַקַּדושׁ", "בָּרוּךְ", "הוּא", "קוֹלוֹ", "עִמָּהֶן.", "דָּבָר", "אַחֵר.", "קוֹל", "רָם.", "הַמְעוּלֶּה", "שֶׁבַּקּוֹלוֹת.", "אָמַר", "רִבִּי", "יִצְחָק.", "לֹא", "קָטוֹן", "וְלֹא", "גָדוֹל", "אֶלָּא", "בֵינוֹנִי."]

abbrev fits (level : Nat) : Bool := level == 1
abbrev sharedVoice (levites divine : Bool) : Bool := levites && divine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 25).take 3 = ["אָמַר", "רִבִּי", "יִצְחָק."]) else
  false

theorem textualCase (l d : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 12).take 7 = ["מְלַמֵּד", "שֶׁשִׁיתֵּף", "הַקַּדושׁ", "בָּרוּךְ", "הוּא", "קוֹלוֹ", "עִמָּהֶן."]) ∧
    (sharedVoice l d = true ↔ (l = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 28).take 6 = ["לֹא", "קָטוֹן", "וְלֹא", "גָדוֹל", "אֶלָּא", "בֵינוֹנִי."]) ∧
    (fits 0 = false ∧ fits 1 = true ∧ fits 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLevitesModerateVoice
