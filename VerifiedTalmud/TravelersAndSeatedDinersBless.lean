import VerifiedTalmud.Catalog
/-! 7:4:5. The first flag marks that they sat down to eat, the second that they eat from one loaf. Walking, each blesses for himself even from one loaf. At an inn they sat, so he invited his colleagues to a common Grace, though each ate his own. -/
namespace Talmud.TravelersAndSeatedDinersBless
open Catalog

def words : List String := ["תַּנִּי", "עֲשָׂרָה", "בְּנֵי", "אָדָם", "שֶׁהָיוּ", "מְהַלְּכִין", "בַּדֶּרֶךְ", "אַף", "עַל", "פִּי", "שֶּׁכּוּלָּם", "אוֹכְלִין", "מִכִּכָּר", "אֶחָד", "כָּל", "אֶחָד", "וְאֶחָד", "מְבָרֵךְ", "לְעַצְמוֹ.", "יָשְׁבוּ", "וְאָכְלוּ", "אַף", "עַל", "פִּי", "שֶׁכָּל", "אֶחָד", "וְאֶחָד", "אוֹכֵל", "מִכִּכָּר", "עַצְמוֹ", "אֶחָד", "מְבָרֵךְ", "עַל", "יְדֵי", "כוּלָּם.", "רִבִּי", "יִרְמְיָה", "זְמִין", "לַחֲבֵרָיָה", "בְּפוּנְדָקָא."]

abbrev oneBlessesForAll (sat sameLoaf : Bool) : Bool := sat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 35).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 7).take 11 = ["אַף", "עַל", "פִּי", "שֶּׁכּוּלָּם", "אוֹכְלִין", "מִכִּכָּר", "אֶחָד", "כָּל", "אֶחָד", "וְאֶחָד", "מְבָרֵךְ"]) ∧
    (oneBlessesForAll false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 35).take 4 = ["רִבִּי", "יִרְמְיָה", "זְמִין", "לַחֲבֵרָיָה"]) ∧
    (oneBlessesForAll true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TravelersAndSeatedDinersBless
