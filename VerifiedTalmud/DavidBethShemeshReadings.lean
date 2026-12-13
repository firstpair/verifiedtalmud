import VerifiedTalmud.Catalog
/-! 2:4:5. Separate the two counts at Beth Shemesh from the four occasions in the exposition of David’s psalm. -/
namespace Talmud.DavidBethShemeshReadings
open Catalog

def words : List String := ["אֵין", "לְךָ", "אָדָם", "בְּיִשְׂרָאֵל", "שֶׁבִּיזֶּה", "עַצְמוֹ", "עַל", "הַמִּצְוֹת", "יוֹתֵר", "מִדָּוִד.", "מִפְּנֵי", "מַה", "בִּיזֶּה", "עַצְמוֹ", "עַל", "הַמִּצְוֹת.", "שֶׁהָיוּ", "מַבִּיטִין", "בָּאָרוֹן", "וּמֵתִים.", "דִּכְתִיב", "וַיַּךְ", "בְּאַנְשֵׁי", "בֵית", "שֶׁמֶשׁ", "וגו׳.", "רִבִּי", "חֲנִינָה", "וְרִבִּי", "מָנָא.", "חַד", "אָמַר.", "וַיַּךְ", "בָּעָם", "שִׁבְעִים", "אִישׁ", "זוֹ", "סַנְהֶדְרִין.", "וַחֲמִשִּׁים", "אֶלֶף", "שֶׁהָיוּ", "שְׁקוּלִין", "כְּנֶגֶד", "חֲמִשִּׁים", "אֶלֶף.", "וְחַד", "אָמַר.", "וַיַּךְ", "בָּעָם", "שִׁבְעִים", "אִישׁ", "זוֹ", "סַנְהֶדְרִין.", "וַחֲמִשִּׁים", "אֶלֶף", "מֵעַם", "הָאָרֶץ.", "כְּתִיב", "שִׁיר", "הַמַּעֲלוֹת", "לְדָוִד", "יי", "לֹא", "גָבַהּ", "לִבִּי", "בְּשָׁעָה", "שֶׁמְשָׁחֵנִי", "שְׁמואֵל.", "וְלֹא", "רָמוּ", "עֵינַיי", "בְּשָׁעָה", "שֶׁהָרַגְתִּי", "אֶת", "גּוֹלְיַת.", "וְלֹא", "הִלַּכְתִּי", "בִּגְדוֹלוֹת", "בְּשָׁעָה", "שֶׁהֶעֱלֵיתִי", "הָאָרוֹן.", "וּבְנִפְלָאוֹת", "מִמֶּנִּי", "בְּשָׁעָה", "שֶׁהֶחֱזִירוּנִי", "לְמַלְכוּתִי.", "אֶלָּא", "אִם", "לֹא", "שִׁיוִּיתִי", "וְדוֹמַמְתִּי", "כְּגָמוּל", "עֲלֵי", "אִמּוֹ", "כַּגָּמוּל", "עָלַי", "נַפְשִׁי.", "כָּהֵן", "יְנֻקָא", "דִּנְחִית", "מִמְּעֵי", "אִימֵּיהּ", "כֵּן", "הֲוָות", "נַפְשִׁי", "עָלַי."]

def dead (additional : Bool) := if additional then 70 + 50000 else 70
inductive Occasion where | anointed | victory | ark | restored deriving DecidableEq
def sequenceOfEvents := [Occasion.anointed, .victory, .ark, .restored]

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 9).take 1 = ["מִדָּוִד."]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 28).take 2 = ["וְרִבִּי", "מָנָא."]) else
  if p = «samuel-(prophet)» then decide ((words.drop 67).take 1 = ["שְׁמואֵל."]) else
  if p = «goliath» then decide ((words.drop 74).take 1 = ["גּוֹלְיַת."]) else
  false

theorem difference  :
    (inPassage «king-david» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 16).take 4 = ["שֶׁהָיוּ", "מַבִּיטִין", "בָּאָרוֹן", "וּמֵתִים."] ∧
     (words.drop 40).take 5 = ["שֶׁהָיוּ", "שְׁקוּלִין", "כְּנֶגֶד", "חֲמִשִּׁים", "אֶלֶף."] ∧
     (words.drop 53).take 4 = ["וַחֲמִשִּׁים", "אֶלֶף", "מֵעַם", "הָאָרֶץ."]) ∧
    (dead true - dead false = 50000 ∧ dead false = 70) := by
  refine ⟨by decide, ?_⟩
  decide

theorem ordering  :
    (inPassage «king-david» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «goliath» = true ∧
     (words.drop 65).take 3 = ["בְּשָׁעָה", "שֶׁמְשָׁחֵנִי", "שְׁמואֵל."] ∧
     (words.drop 71).take 4 = ["בְּשָׁעָה", "שֶׁהָרַגְתִּי", "אֶת", "גּוֹלְיַת."] ∧
     (words.drop 78).take 3 = ["בְּשָׁעָה", "שֶׁהֶעֱלֵיתִי", "הָאָרוֹן."] ∧
     (words.drop 83).take 3 = ["בְּשָׁעָה", "שֶׁהֶחֱזִירוּנִי", "לְמַלְכוּתִי."]) ∧
    (sequenceOfEvents.Nodup ∧ sequenceOfEvents.take 2 = [.anointed, .victory] ∧ sequenceOfEvents.drop 2 = [.ark, .restored]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidBethShemeshReadings
