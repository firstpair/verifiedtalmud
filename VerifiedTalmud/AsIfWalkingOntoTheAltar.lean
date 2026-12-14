import VerifiedTalmud.Catalog
/-! 2:2:9. Count them: head 1, two forelegs, two flanks, and five more (leg, breast, windpipe, tail, leg), ten in all. The first flag marks the head brought first, the second the leg next. It should look as if the animal walked onto the altar. Rebbi Mana’s remark is not modeled and he is not named. -/
namespace Talmud.AsIfWalkingOntoTheAltar
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָה.", "הָרֹאשׁ", "וְהָרֶגֶל", "הֶחָזֶה", "וְהַגֵּרָה", "וּשְׁתֵּי", "יָדַיִם", "וּשְׁתֵּי", "דְפָנוֹת", "הָעוֹקֶץ", "וְהָרֶגֶל.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "טַעֲמָא", "דְבֶן", "עַזַּאי.", "וְהִקְטַרְתָּ", "אֶת", "כָּל", "הָאַיִל", "הַמִּזְבֵּחָה.", "כְּדֵי", "שֶׁיְּהֵא", "נִרְאֶה", "כִּמְהַלֵּךְ", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ.", "הָרֹאשׁ", "וְהָרֶגֶל.", "וְאַתְּ", "אָמַר", "הָכֵין.", "אָמַר", "רִבִּי", "מָנָא.", "פָּשַׁט", "רֹאשָׁהּ.", "עָקַר", "רַגְלָהּ."]

abbrev pieces (head foreLegs flanks rest : Nat) : Nat := head + foreLegs + flanks + rest
abbrev walks (headFirst legNext : Bool) := headFirst && legNext

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «shimon-b-azzai» then decide ((words.drop 15).take 3 = ["טַעֲמָא", "דְבֶן", "עַזַּאי."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 2).take 10 = ["הָרֹאשׁ", "וְהָרֶגֶל", "הֶחָזֶה", "וְהַגֵּרָה", "וּשְׁתֵּי", "יָדַיִם", "וּשְׁתֵּי", "דְפָנוֹת", "הָעוֹקֶץ", "וְהָרֶגֶל."]) ∧
    (pieces 1 2 2 5 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 23).take 7 = ["כְּדֵי", "שֶׁיְּהֵא", "נִרְאֶה", "כִּמְהַלֵּךְ", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ."]) ∧
    (walks true true = true ∧ walks false l = false ∧ walks true false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AsIfWalkingOntoTheAltar
