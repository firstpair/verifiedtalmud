import VerifiedTalmud.Catalog
/-! 2:9:5. The flags mark a priestly gift and that it has value for the one who gives it. She is betrothed even if the man is an Israel. The flags mark heave inherited from the maternal grandfather and that he was a Cohen. That is how an Israel comes to hold heave. -/
namespace Talmud.BetrothalWithPriestlyGifts
open Catalog

def words : List String := ["מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "הַמְקַדֵּשׁ", "בִּתְרוּמוֹת", "וּבְמַעְשְׂרוֹת", "וּבְמַתָּנוֹת", "וּבְמֵי", "חַטָּאת", "הֲרֵי", "זוּ", "מְקוּדֶּשֶׁת", "אַף", "עַל", "פִּי", "יִשְׂרָאֵל.", "פָּתַר", "לָהּ", "בְּתְרוּמָה", "שֶׁנָּ‍פְלָה", "לוֹ", "מִשֶּׁלַּאֲבִי", "אִמּוֹ", "כֹהֵן."]

abbrev betrothed (priestlyGift valueToGiver : Bool) : Bool := priestlyGift && valueToGiver
abbrev inheritedHeave (fromMothersFather fatherWasCohen : Bool) : Bool := fromMothersFather && fatherWasCohen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase (g v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 7 = ["הֲרֵי", "זוּ", "מְקוּדֶּשֶׁת", "אַף", "עַל", "פִּי", "יִשְׂרָאֵל."]) ∧
    (betrothed g v = true ↔ g = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases v <;> decide

theorem consequence (m c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 8 = ["פָּתַר", "לָהּ", "בְּתְרוּמָה", "שֶׁנָּ‍פְלָה", "לוֹ", "מִשֶּׁלַּאֲבִי", "אִמּוֹ", "כֹהֵן."]) ∧
    (inheritedHeave m c = true ↔ m = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.BetrothalWithPriestlyGifts
