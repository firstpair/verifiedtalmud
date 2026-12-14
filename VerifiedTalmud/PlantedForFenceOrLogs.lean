import VerifiedTalmud.Catalog
/-! 1:1:4. The flags mark planting for fencing, logs or wood, and planting a kind suited to that use. An unsuited kind is obligated. The flags mark planting for wood and changing the usual way of planting: close together for wood, lopping for logs, the fence line for a fence. The change proves the purpose. -/
namespace Talmud.PlantedForFenceOrLogs
open Catalog

def words : List String := ["תַּנֵּי", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "בַּמֶּה", "דְּבָרִים", "אֲמוּרִים", "בִּזְמָן", "שֶׁנָּטַע", "לִסְיָיג", "וּלְקוֹרוֹת", "וּלְעֵצִים", "דָּבָר", "שֶׁהוּא", "רָאוּי", "לָהֶם.", "נָטַע", "דָּבָר", "שֶׁאֵינוֹ", "רָאוּי", "לָהֶן", "חַיָיב.", "יְאוּת", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "מַה", "טַעֲמוֹן", "דְּרַבָּנִין.", "אָמַר", "רִבִּי", "זְעִירָא", "בִּמְשַׁנֶּה", "סֵדֶר", "נְטִיעָתָם", "לָעֵצִים", "בְּרוֹצַף", "לְקוֹרוֹת", "בִּמְשַׁפֶּה", "לִסְיָיג", "מְקוֹם", "הַסְּיָיג", "מוֹכִיחַ", "עָלָיו."]

abbrev exemptForSimeon (forWood suitableKind : Bool) : Bool := forWood && suitableKind
abbrev exemptForRabbis (forWood changedPlanting : Bool) : Bool := forWood && changedPlanting

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 5 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר"]) else
  if p = «rav-zera» then decide ((words.drop 33).take 4 = ["אָמַר", "רִבִּי", "זְעִירָא", "בִּמְשַׁנֶּה"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 18).take 6 = ["נָטַע", "דָּבָר", "שֶׁאֵינוֹ", "רָאוּי", "לָהֶן", "חַיָיב."]) ∧
    (exemptForSimeon f s = true ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (f c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 36).take 3 = ["בִּמְשַׁנֶּה", "סֵדֶר", "נְטִיעָתָם"]) ∧
    (exemptForRabbis f c = true ↔ f = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

end Talmud.PlantedForFenceOrLogs
