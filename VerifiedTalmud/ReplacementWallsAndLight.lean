import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.WindowDistances
/-! 2:4:1. The school of Yannai, La and Yose identify settings for the rule. Conditional on its application, compute the minimum widening in cubits without resolving those readings. Regroup the stated dimensions in the earlier model attributed to Yose son of Bun. Above and below concern the possibility of looking in, and the facing wall concerns loss of light. -/
namespace Talmud.ReplacementWallsAndLight
open Catalog

def words : List String := ["משנה:", "מִי", "שֶׁהָיָה", "כּוֹתְלוֹ", "סָמוּךְ", "לְכוֹתֶל", "חֲבֵירוֹ", "לֹא", "יִסְמוֹךְ", "לוֹ", "כוֹתֶל", "אַחֵר", "אֶלָּא", "אִם", "כֵּן", "הִרְחִיק", "מִמֶּנּוּ", "אַרְבַּע", "אַמּוֹת.", "וּבַחֲלוֹנוֹת", "מִלְּמַעֲלָן", "וּמִלְּמַטָּן", "וּמִכְּנֶגְדָּן", "אַרְבַּע", "אַמּוֹת."]
def context2s4p2 : List String := ["הלכה:", "מִי", "שֶׁהָיָה", "כּוֹתְלוֹ", "כול׳.", "דְּבֵי", "רִבִּי", "יַנַּאי", "אָמְרֵי.", "בְּבָאִין", "לְיַישֵּׁב", "עִיר", "בַּתְּחִילָּה", "הִיא", "מַתְנִיתָא.", "אָמַר", "רִבִּי", "לָא.", "בְּכוֹתֶל", "אָטוּם", "הִיא", "מַתְנִיתָא.", "אָמַר", "רִבִּי", "יוֹסֵי.", "בְּכוֹתֶל", "סוֹדְמִין", "הִיא", "מַתְנִיתָא.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "וּבַחֲלוֹנוֹת", "בֵּין", "מִלְּמַעֲלָן", "בֵּין", "מִלְּמַטָּן", "בֵּין", "מִכְּנֶגְדָּן", "אַרְבַּע", "אַמּוֹת.", "מִלְּמַעֲלָן", "ד̇", "אַמּוֹת", "שֶׁלֹּא", "יְהֵא", "עוֹמֵד", "וְרוֹאֶה.", "מִלְּמַטָּן", "ד̇", "אַמּוֹת", "שֶׁלֹּא", "יְהֵא", "עוֹמֵד", "וְרוֹאֶה.", "מִכְּנֶגְדָּן", "שֶׁלֹּא", "יַאֲפִיל", "אֶת", "הַצְּדָדָין.", "וְתַנֵּי", "כֵן.", "מַרְחִיקִין", "הַכּוֹתֶל", "מִן", "הַחֲלוֹן", "כִּמְלֹא", "חֲלוֹן."]


open WindowDistances
def privacyAndLight (a b f : Nat) := 4 ≤ min a b ∧ 4 ≤ f

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((context2s4p2.drop 5).take 3 = ["דְּבֵי", "רִבִּי", "יַנַּאי"]) else
  if p = «rabbi-ila-jerusalem» then decide ((context2s4p2.drop 15).take 3 = ["אָמַר", "רִבִּי", "לָא."]) else
  if p = «yose-barrier-wall» then decide ((context2s4p2.drop 22).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((context2s4p2.drop 29).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem setting (d extra : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «yose-barrier-wall» = true ∧
     (words.drop 7).take 12 = ["לֹא", "יִסְמוֹךְ", "לוֹ", "כוֹתֶל", "אַחֵר", "אֶלָּא", "אִם", "כֵּן", "הִרְחִיק", "מִמֶּנּוּ", "אַרְבַּע", "אַמּוֹת."]) ∧
    (4 ≤ d + extra ↔ 4 - d ≤ extra) := by
  refine ⟨by decide, ?_⟩
  omega

theorem twoPurposes (a b f : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 19).take 6 = ["וּבַחֲלוֹנוֹת", "מִלְּמַעֲלָן", "וּמִלְּמַטָּן", "וּמִכְּנֶגְדָּן", "אַרְבַּע", "אַמּוֹת."]) ∧
    (clear «rebbi-yose-b-rebbu-abun» a b f ↔ privacyAndLight a b f) := by
  refine ⟨by decide, ?_⟩
  rw [WindowDistances.minimum]
  unfold privacyAndLight
  omega

end Talmud.ReplacementWallsAndLight
