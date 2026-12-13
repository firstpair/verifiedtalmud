import VerifiedTalmud.Catalog
/-! 1:2:27. In the discussion following Rabbi Shmuel bar Naḥman’s report, the eighth marks arrival and the sixteenth completion. Counting both periods inclusively counts the transition date twice. On the printed three-day reading, a consecutive inclusive period ending on the sixteenth must start on the fourteenth. It cannot fill the whole period from the eighth. -/
namespace Talmud.ConsecrationThreeMilestones
open Catalog

def words : List String := ["כְּתִיב", "כָּל", "לְבָבוֹ", "הֵכִין", "לִדְרוֹשׁ", "הָאֱלֹהִים", "וְלַעֲשׂוֹת", "וּלְלַמֵּד", "בְּישְׂרָאֵל", "חֹק", "וּמִשְׁפָּט.", "רִבִּי", "סִימוֹן", "בַּר", "זְבִיד", "וְרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן.", "חַד", "אָמַר.", "אֲפִילוֹ", "כַמָּה", "עָשָׂה", "לְטָהֳרַת", "הַקּוֹדֶשׁ", "לֹא", "יָצָא", "יְדֵי", "טָהֳרַת", "הַקּוֹדֶשׁ.", "וְחַד", "אָמַר.", "אֲפִילוּ", "כָּל", "מַעֲשִׂים", "טוֹבִים", "שֶׁעוֹשִׂין", "לְטָהֳרַת", "הַקּוֹדֶשׁ", "לֹא", "יָצָא", "יְדֵי", "טָהֳרַת", "הַקּוֹדֶשׁ.", "כְּתִיב", "וַיָּחֵילּוּ", "בְּאֶחָד", "לַחוֹדֶשׁ", "הָרִאשׁוֹן", "לְקַדֵּשׁ", "וּבְיוֹם", "שְׁמוֹנָה", "לַחוֹדֶשׁ", "בָּאוּ", "לְאוּלָם", "יי", "וַיְקַדְּשׁוּ", "אֶת", "בֵּית", "יי", "לְיָמִים", "שְׁלֹשָׁה", "וּבְיוֹם", "שִׁשָּׁה", "עָשָׂר", "לַחוֹדֶשׁ", "הָרִאשׁוֹן", "כִּילּוּ.", "וַהֲלֹא", "לְיוֹם", "אֶחָד", "הָיוּ", "יְכוֹלִין", "לְבָעֵר", "כָּל", "עֲבוֹדָה", "זָרָה", "שֶׁהָיָה", "שָׁם.", "אָמַר", "רִבִּי", "אִידִי.", "מִפְּנֵי", "צַלְמֵי", "כַשְׂדִּים", "שֶׁהָיוּ", "חֲקוּקִים", "בַּשָּׁשַׁר."]

def spanDays (a b : Nat) := b+1-a

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 15).take 4 = ["וְרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן."]) else
  false

theorem textualCase (start arrive finish : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 46).take 11 = ["וַיָּחֵילּוּ", "בְּאֶחָד", "לַחוֹדֶשׁ", "הָרִאשׁוֹן", "לְקַדֵּשׁ", "וּבְיוֹם", "שְׁמוֹנָה", "לַחוֹדֶשׁ", "בָּאוּ", "לְאוּלָם", "יי"] ∧
     (words.drop 63).take 6 = ["וּבְיוֹם", "שִׁשָּׁה", "עָשָׂר", "לַחוֹדֶשׁ", "הָרִאשׁוֹן", "כִּילּוּ."]) ∧
    (start = 1 → arrive = 8 → finish = 16 → spanDays start arrive + spanDays arrive finish = spanDays start finish + 1) := by
  refine ⟨by decide, ?_⟩
  unfold spanDays
  omega

theorem consequence (a : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 57).take 12 = ["וַיְקַדְּשׁוּ", "אֶת", "בֵּית", "יי", "לְיָמִים", "שְׁלֹשָׁה", "וּבְיוֹם", "שִׁשָּׁה", "עָשָׂר", "לַחוֹדֶשׁ", "הָרִאשׁוֹן", "כִּילּוּ."]) ∧
    (spanDays a 16 = 3 ↔ a = 14 ∧ a > 8) := by
  refine ⟨by decide, ?_⟩
  unfold spanDays
  omega

end Talmud.ConsecrationThreeMilestones
