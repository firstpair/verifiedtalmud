import VerifiedTalmud.Catalog
/-! 12:3:3–4. In Rabbi Immi’s analogy consider only the north and south sides. Exchanging positions preserves both assignments exactly for boards from the same side. The model checks stability of the board analogy. It does not transfer that rule to the later question of precedence in learning. -/
namespace Talmud.ImmiBoardPlacement
open Catalog

def paragraph3 : List String := ["אִילִּין", "דְּרִבִּי", "הוֹשַׁעְיָה", "וּדְבַר", "פָּזִי", "הֲווֹן", "שְׁאֵלִין", "בִּשְׁלָמֵיהּ", "דִּנְשִׂיָיא", "בְּכָל", "יוֹם.", "וַהֲווֹן", "אִילֵּין", "דְּרִבִּי", "הוֹשַׁעְיָה", "עֲלִין", "קַדְמַאי", "וְנָפְקִין", "קַדְמַאי.", "אָזְלִין", "אִילֵּין", "דְּבַר", "פָּזִי", "וְאִיתְחַתְּנוּן", "בִּנְשִׂיאוּתָא.", "אֲתוֹן", "בְּעָיָין", "מֵיעוֹל", "קַדְמַאי.", "אִישְׁתָּאִלַת", "לְרִבִּי", "אִימִּי.", "אָמַר", "לוֹן", "רִבִּי", "אִימִּי.", "וַהֲקֵמוֹתָ", "אֶת", "הַמִּשְׁכָּן", "כְּמִשְׁפָּטוֹ.", "וְכִי", "יֵשׁ", "מִשְׁפָּט", "לָעֵצִים.", "אֶלָּא", "אֵי", "זֶה", "קֶרֶשׁ", "זָכָה", "לְהִינָּתֵן", "בַּצָּפוֹן", "יִינָּתֵן", "בַּצָּפוֹן.", "בַּדָּרוֹם", "יִינָּתֵן", "בַּדָּרוֹם."]
def paragraph4 : List String := ["תְּרֵין", "זַרְעִיין", "הֲווֹן", "בְּצִיפֹּרִין", "בּוּלֶוּוטַיָּא", "וּפָגָנָיָּא.", "הֲווֹן", "שְׁאֵלִין", "בִּשְׁלָמֵיהּ", "דִּנְשִׂיָיא", "בְּכָל", "יוֹם.", "וַהֲווֹן", "בּוּלֶוּוטַיָּא", "עֲלִין", "קַדְמַיי", "וְנָפְקִין", "קֵדְמַיי.", "אָזְלוֹן", "פָּגָנָיָיא", "וְזָכוֹן", "בָּאוֹרַיְתָא.", "אֲתוֹן", "בָּעוּ", "מֵיעוֹל", "קַדְמַיי.", "אִישְׁתָּאִלַת", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "שָׁאֲלָהּ", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "לְרִבִּי", "יוֹחָנָן.", "עֲאַל", "רִבִּי", "יוֹחָנָן", "וּדְרָשָׁהּ", "בְּבֵי", "מִדְרָשָׁא", "דְרִבִּי", "בְנָיָיה.", "אֲפִילוּ", "מַמְזֵר", "תַּלְמִיד", "חָכָם", "וְכֹהֵן", "גָּדוֹל", "עַם", "הָאָרֶץ.", "מַמְזֵר", "תַּלְמִיד", "חָכָם", "קוֹדֵם", "לְכֹהֵן", "גָּדוֹל", "עַם", "הָאָרֶץ.", "סָבְרִין", "מֵימַר.", "לִפְּדוֹת", "וְלִכְסוּת", "וּלְהַחֲיוֹת.", "הָא", "לִישִׁיבָה", "לֹא.", "אָמַר", "רִבִּי", "אַבִּין.", "אַף", "לִישִׁיבָה.", "מַה", "טַעֲמָא.", "יְקָרָה", "הִיא", "מִפְּנִינִים.", "אֲפִילוּ", "מִזֶּה", "שֶׁהוּא", "נִכְנַס", "לִפְנַיי", "לְפְנִים."]

def words : List String := paragraph3 ++ paragraph4
abbrev retained (oldNorth newNorth : Bool) := oldNorth = newNorth

def inPassage (p : Person) : Bool :=
  if p = «rebbi-immi» then decide ((words.drop 31).take 1 = ["אִימִּי."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 86).take 1 = ["לָקִישׁ."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 93).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rebbi-immi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 8 = ["אֵי", "זֶה", "קֶרֶשׁ", "זָכָה", "לְהִינָּתֵן", "בַּצָּפוֹן", "יִינָּתֵן", "בַּצָּפוֹן."] ∧
     (words.drop 53).take 3 = ["בַּדָּרוֹם", "יִינָּתֵן", "בַּדָּרוֹם."]) ∧
    ((retained a b ∧ retained b a) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rebbi-immi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 4 = ["וַהֲקֵמוֹתָ", "אֶת", "הַמִּשְׁכָּן", "כְּמִשְׁפָּטוֹ."] ∧
     (words.drop 50).take 3 = ["בַּצָּפוֹן", "יִינָּתֵן", "בַּצָּפוֹן."] ∧
     (words.drop 53).take 3 = ["בַּדָּרוֹם", "יִינָּתֵן", "בַּדָּרוֹם."]) ∧
    (retained a b → retained b c → retained a c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.ImmiBoardPlacement
