import VerifiedTalmud.Catalog
/-! 3:4:4. Count the pounds of gold pledged and mark that the gift was freely given. He pledged one pound of gold. The flag marks a freely given gift. The rabbi seated him beside himself, reading “a man’s gift makes room for him”. The text says “Rebbi Ḥiyya the Elder” seated him; the translator corrects this to Rebbi Ḥiyya bar Abba, and only he is named here. -/
namespace Talmud.PoundOfGoldPledgedInTiberias
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בַּר", "בָּא", "עֲבִיד", "פְסִיקָה", "בָּהֵין", "בֵּית", "מִדְרָשָׁא", "דְטִיבֵּרִיָּא.", "וַהֲווֹן", "תַּמָּן", "מִן", "אִילֵּין", "דְּבַר", "סִילֵנִי.", "וּפְסַק", "חָדָא", "לִיטְרָא", "דְהַב.", "נְטָלוֹ", "רִבִּי", "חִיָיה", "רַבָּה", "וְהוֹשִׁיבוֹ", "אֶצְלוֹ", "וְקָרָא", "עָלָיו", "הַפָּסוּק", "הַזֶּה", "מַתָּן", "אָדָם", "יַרְחִיב", "לוֹ", "וגו׳."]

abbrev honored (pledgedLitrae : Nat) (freelyGiven : Bool) : Bool := decide (pledgedLitrae ≥ 1) && freelyGiven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 5 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא", "עֲבִיד"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 16).take 4 = ["וּפְסַק", "חָדָא", "לִיטְרָא", "דְהַב."]) ∧
    (honored 1 true = true ∧ honored 0 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 30).take 4 = ["מַתָּן", "אָדָם", "יַרְחִיב", "לוֹ"]) ∧
    (honored 1 g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PoundOfGoldPledgedInTiberias
