import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EqualHearing
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 4:1:6–7.
MODELING: Distinguish the rejected social equality inference and the equal treatment conditions transmitted by Rabbi Yose son of Rabbi Abun and Rabbi Huna. Each procedural variable denotes parity. -/

def hearing (p : Person) (posture : Prop) (speech : Prop) (face : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ posture ∧ speech ∧ face

def attribution6 : List String := ["הָתִיב", "רִבִּי", "חַגַּיי", "קוֹמֵי", "רִבִּי", "יוּסֵי.", "וְהָכְתִיב", "וְעָמְדוּ", "שְׁנֵי", "הָאֲנָשִׁים.", "מִיעוּט", "אֲנָשִׁים", "שְׁנַיִם.", "וּמַה", "תַלְמוּד", "לוֹמַר", "שְׁנֵי.", "שֶׁיְּהוּ", "שְׁנֵיהֶן", "שָׁוִין.", "וְהָכְתִיב", "לֹא", "תַטֶּה", "מִשְׁפַּט", "גֵּר", "יָתוֹם.", "הֲרֵי", "מָצִינוּ", "גֵר", "דָּן", "עִם", "מִי", "שֶׁאֵינוֹ", "גֵר.", "יָתוֹם", "דָּן", "עִם", "מִי", "שֶׁאֵינוֹ", "יָתוֹם.", "אַלְמָנָה", "עִם", "בְּעוּלַּת", "בַּעַל.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "שְׁנֵי.", "מוּפְנֶה", "לְהַקִּישׁ", "וְלָדוּן", "הִימֶּינּוּ", "גְזֵירָה", "שָׁוָה.", "נֶאֱמַר", "כָּאן", "שְׁנֵי", "וְנֶאֱמַר", "לְהַלָּן", "וַיִּשָּׁאֲרוּ", "שְׁנֵי", "אֲנָשִׁים", "בַּמַּחֲנֶה.", "מַה", "לְהַלָּן", "אֲנָשִׁים", "וְלֹא", "נָשִׁים", "וְלֹא", "קְטַנִּים", "אַף", "כָּאן", "אֲנָשִׁים", "וְלֹא", "נָשִׁים", "וְלֹא", "קְטַנִּים.", "הֲרֵי", "לָמַדְנוּ", "שֶׁאֵין", "הָאִשָּׁה", "דָנָה.", "מֵעַתָּה", "אֵין", "הָאִשָּׁה", "מֵעִידָה."]
def attribution7 : List String := ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "רִבִּי", "הוּנָא", "בְּשֵׁם", "רִבִּי", "יוֹסֵי.", "נֶאֱמַר", "כָּאן", "שְׁנֵי", "וְנֶאֱמַר", "לְהַלָּן", "עַל", "פִּי", "שְׁנַיִם", "עֵדִים.", "מַה", "לְהַלָּן", "עַל", "פִּי", "שְׁנַיִם", "עֵדִים", "אַף", "כָּאן", "עַל", "פִּי", "שְׁנַיִם", "עֵדִים.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "שְׁנֵי.", "שֶׁלֹּא", "יְהֵא", "אֶחָד", "עוֹמֵד", "וְאֶחָד", "יוֹשֵׁב.", "אֶחָד", "מְדַבֵּר", "כָּל", "צוֹרְכוֹ", "וּלְאֶחָד", "אוֹמֵר", "לוֹ.", "קַצֵּר", "דְּבָרֶיךָ.", "כְּנֶגֶד", "אֶחָד", "מַאֲרִיךְ", "פָּנִים", "וּכְנֶגֶד", "אֶחָד", "מֵעִיז", "פָּנִים."]

def participant (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((attribution6.drop 1).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution6.drop 4).take 2 = ["רִבִּי", "יוּסֵי."]) else
  if p = «rebbi-huna» then decide ((attribution7.drop 5).take 2 = ["רִבִּי", "הוּנָא"]) else
  false

theorem mixedRanks (sameRank : Prop) (posture : Prop) (speech : Prop) (face : Prop) : (participant «rabbi-haggai» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-huna» = true) ∧
    (posture → speech → ¬sameRank → (¬(hearing «rebbi-yose-b-rebbu-abun» posture speech face ↔ sameRank) ↔ face)) := by
  refine ⟨by decide, ?_⟩
  unfold hearing at *
  grind

theorem socialParityInsufficient (sameRank : Prop) (posture : Prop) (speech : Prop) (face : Prop) : (participant «rabbi-haggai» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-huna» = true) ∧
    (sameRank → face → (¬hearing «rebbi-yose-b-rebbu-abun» posture speech face ↔ ¬posture ∨ ¬speech)) := by
  refine ⟨by decide, ?_⟩
  unfold hearing at *
  grind

end Talmud.EqualHearing
