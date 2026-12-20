import VerifiedTalmud.Catalog
/-! 1:1:1. Take the mutually agreed partition, leaving the separate issue of compulsion to Rabbi Yoḥanan’s discussion. In half-handbreadths, a centered division of the prescribed total determines each contribution uniquely. The four recorded totals are distinct. The division into equal contributions is consistent with the stated joint claim after collapse. No ownership rule for a disputed initial division is inferred. -/
namespace Talmud.CustomAndTheJointWall
open Catalog

def words : List String := ["משנה:", "הַשּׁוּתָפִין", "שֶׁרָצוּ", "לַעֲשׂוֹת", "מְחִיצָה", "בֶחָצֵר", "בּוֹנִין", "אֶת", "הַכּוֹתֶל", "בָּאֶמְצַע.", "מְקוֹם", "שֶׁנָּהֲגוּ", "לִבְנוֹת", "גָּוִיל", "גָּזִית", "כְּפִיסִין", "וּלְבֵינִים", "בּוֹנִים", "הַכֹּל", "כְּמִנְהַג", "הַמְּדִינָה.", "בַּגָּוִיל", "זֶה", "נוֹתֵן", "שְׁלֹשָׁה", "טְפָחִים", "וְזֶה", "נוֹתֵן", "שְׁלֹשָׁה", "טְפָחִים.", "בַּגָּזִית", "זֶה", "נוֹתֵן", "טִפְחַיִים", "וּמֶחֱצָה", "וְזֶה", "נוֹתֵן", "טִפְחַיִים", "וּמֶחֱצָה.", "בַּכְּפִיסִין", "זֶה", "נוֹתֵן", "טִפְחַיִים", "וְזֶה", "נוֹתֵן", "טִפְחַיִים.", "בַּלְּבֵינִים", "זֶה", "נוֹתֵן", "טֶפַח", "וּמֶחֱצָה", "וְזֶה", "נוֹתֵן", "טֶפַח", "וּמֶחֱצָה.", "לְפִיכָךְ", "אִם", "נָפַל", "הַכּוֹתֶל", "הַמָּקוֹם", "וְהָאֲבָנִים", "שֶׁל", "שְׁנֵיהֶן."]
def context1s1p2 : List String := ["הלכה:", "הַשּׁוּתָפִין", "שֶׁרָצוּ", "לַעֲשׂוֹת", "מְחִיצָה", "כול׳.", "הֵיךְ", "תַּנִּינָן", "תַּמָּן.", "אֵין", "חוֹלְקִין", "אֶת", "הֶחָצֵר", "עַד", "שֶׁיְּהֵא", "אַרְבַּע", "אַמּוֹת", "לָזֶה", "וְאַרְבַּע", "אַמּוֹת", "לָזֶה.", "אָמְרֵי.", "תַּמָּן", "בְּשֶׁאֵין", "שְׁנֵיהֶן", "רוֹצִין.", "בְּרַם", "הָכָא", "בְּשֶׁשְּׁנֵיהֶן", "רוֹצִין.", "וַאֲפִילוּ", "תֵימַר", "הָכָא", "בְּשֶׁאֵין", "שְׁנֵיהֶן", "רוֹצִין.", "רָצָה", "זֶה", "כוֹפִין", "לָזֶה.", "רָצָה", "זֶה", "כוֹפִין", "לָזֶה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "כּוֹפִין", "בַּחֲצֵירוֹת", "וְאֵין", "כּוֹפִין", "בַּגַּגּוֹת.", "רִבִּי", "נָסָה", "סְבַר", "מֵימַר.", "בֶּחָצֵר", "שֶׁהִיא", "לְמַעֲלָה", "מִן", "הַגַּג.", "אֲבָל", "גַּג", "שֶׁהוּא", "לְמַעֲלָה", "מִן", "הֶחָצֵר", "כּוֹפִין.", "רִבִּי", "יוֹחָנָן", "סְבַר", "מֵימַר.", "בֶּחָצֵר", "שֶׁהִיא", "לְמַעֲלָה", "מִן", "הַגַּג", "כּוֹפִין.", "אֲבָל", "גַּג", "שֶׁהוּא", "לְמַעֲלָה", "מִן", "הֶחָצֵר", "אֵין", "כּוֹפִין."]


inductive Material where
  | rough | dressed | halfBricks | wholeBricks
  deriving DecidableEq
def share : Material → Nat
  | .rough => 6
  | .dressed => 5
  | .halfBricks => 4
  | .wholeBricks => 3
def across (m : Material) := share m + share m

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context1s1p2.drop 44).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem centered (m : Material) (l r : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context1s1p2.drop 26).take 4 = ["בְּרַם", "הָכָא", "בְּשֶׁשְּׁנֵיהֶן", "רוֹצִין."] ∧
     (words.drop 1).take 9 = ["הַשּׁוּתָפִין", "שֶׁרָצוּ", "לַעֲשׂוֹת", "מְחִיצָה", "בֶחָצֵר", "בּוֹנִין", "אֶת", "הַכּוֹתֶל", "בָּאֶמְצַע."] ∧
     (words.drop 17).take 4 = ["בּוֹנִים", "הַכֹּל", "כְּמִנְהַג", "הַמְּדִינָה."]) ∧
    (l + r = across m → l = r → l = share m ∧ r = share m) := by
  refine ⟨by decide, ?_⟩
  unfold across
  omega

theorem thicknesses (a b : Material) :
    ((words.drop 21).take 5 = ["בַּגָּוִיל", "זֶה", "נוֹתֵן", "שְׁלֹשָׁה", "טְפָחִים"] ∧
     (words.drop 30).take 5 = ["בַּגָּזִית", "זֶה", "נוֹתֵן", "טִפְחַיִים", "וּמֶחֱצָה"] ∧
     (words.drop 39).take 4 = ["בַּכְּפִיסִין", "זֶה", "נוֹתֵן", "טִפְחַיִים"] ∧
     (words.drop 46).take 5 = ["בַּלְּבֵינִים", "זֶה", "נוֹתֵן", "טֶפַח", "וּמֶחֱצָה"] ∧
     (words.drop 59).take 4 = ["הַמָּקוֹם", "וְהָאֲבָנִים", "שֶׁל", "שְׁנֵיהֶן."]) ∧
    ((across a = across b ↔ a = b) ∧ (across a = 12 ∨ across a = 10 ∨ across a = 8 ∨ across a = 6)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CustomAndTheJointWall
