import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:1:34. The stated rule treats remains assembled from two bodies as impure, unlike the Sages’ ruling. After the physician reported no single-body spine or skull, Akiva voted for purity. The parallel examination in Nazir 52a identifies the physician as Todos. -/
namespace Talmud.AkivaVoteAtLod
open Catalog

def words : List String := ["וְהֵן", "אַשְׁכַּחְנָן", "דְּרִבִּי", "עֲקִיבָה", "פַּלִּיג", "עַל", "רַבָּנִין", "וְלָא", "עָבַד", "עוּבְדָּא", "כְּוָותֵיהּ.", "כַּיִי", "דְּתַנִּינָן", "תַּמָּן", "הַשִּׁדְרָה", "וְהַגּוּלְגּוֹלֶת", "מִשְּׁנֵי", "מֵתִים.", "אֵבֶר", "מִן", "הַמֵּת", "מִשְּׁנֵי", "מֵתִים.", "רְבִיעִית", "דָּם", "מִשְּׁנֵי", "מֵתִים.", "וְרוֹבַע", "עֲצָמוֹת", "מִשְּׁנֵי", "מֵתִים.", "אֵבֶר", "מִן", "הַחַי", "מִשְׁנֵי", "אֲנָשִׁים.", "רִבִּי", "עֲקִיבָא", "מְטַמֵּא", "וַחֲכָמִים", "מְטָהֲרִין.", "תַּנִּי", "מַעֲשֶׂה", "שֶׁהֵבִיאוּ", "קוּפָּה", "מְלֵאָה", "עֲצָמוֹת", "מִכְּפַר", "טַּבִּי", "וְהִנִּיחוּהָ", "בָּאַוִּיר", "הַכְּנֶסֶת", "בְּלוֹד.", "וְנִכְנַס", "תּוֹדְרוֹס", "הָרוֹפֶא", "וְנִכְנְסוּ", "כָּל", "הָרוֹפְאִים", "עִמּוֹ.", "אָמַר", "תּוֹדְרוֹס", "הָרוֹפֶא", "אֵין", "כַּאן", "שִׁדְרָה", "מִמֵּת", "אֶחָד", "וְלֹא", "גוּלְגּוֹלֶת", "מִמֵּת", "אֶחָד.", "אָמְרוּ", "הוֹאִיל", "וְיֵשׁ", "כַּאן", "מְטָהֲרִין", "וְיֵשׁ", "כַּאן", "מְטַמְּאִין.", "נַעֲמוֹד", "עַל", "הַמִּנְיָין.", "הִתְחִילוּ", "מֵרִבִּי", "עֲקִיבָה", "וְטִיהֵר.", "אָמְרוּ", "לוֹ", "הוֹאִיל", "וְהָיִיתָ", "מְטַמֵּא", "וְטִיהַרְתָּ", "טָהוֹר."]

inductive Occasion where
  | statedRule
  | voteAtLod
def declaresImpure : Occasion → Bool
  | .statedRule => true
  | .voteAtLod => false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 36).take 3 = ["רִבִּי", "עֲקִיבָא", "מְטַמֵּא"]) else
  if p = «todos-the-physician» then decide ((words.drop 60).take 3 = ["אָמַר", "תּוֹדְרוֹס", "הָרוֹפֶא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «todos-the-physician» = true ∧
     (words.drop 36).take 5 = ["רִבִּי", "עֲקִיבָא", "מְטַמֵּא", "וַחֲכָמִים", "מְטָהֲרִין."]) ∧
    (declaresImpure .statedRule = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «todos-the-physician» = true ∧
     (words.drop 63).take 9 = ["אֵין", "כַּאן", "שִׁדְרָה", "מִמֵּת", "אֶחָד", "וְלֹא", "גוּלְגּוֹלֶת", "מִמֵּת", "אֶחָד."] ∧
     (words.drop 83).take 4 = ["הִתְחִילוּ", "מֵרִבִּי", "עֲקִיבָה", "וְטִיהֵר."]) ∧
    (declaresImpure .voteAtLod = false ∧ declaresImpure .voteAtLod ≠ declaresImpure .statedRule) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaVoteAtLod
