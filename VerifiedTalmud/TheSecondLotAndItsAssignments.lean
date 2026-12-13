import VerifiedTalmud.Catalog
/-! 2:2:1. Counting the first four tasks separately, thirteen winners leave exactly nine carrying assignments. Ben Azzai’s report before Rabbi Akiva concerns their order. Allowing one carrier each for flour, griddle cakes and wine leaves six of the nine places for the listed groups of animal parts. Reordering those groups does not change the total. -/
namespace Talmud.TheSecondLotAndItsAssignments
open Catalog

def words : List String := ["משנה:", "הַפַּיִיס", "הַשֵּׁנִי", "מִי", "שׁוֹחֵט", "מִי", "זוֹרֵק", "מִי", "מְדַשֵּׁן", "אֶת", "הַמִּזְבֵּחַ", "הַפְּנִימִי", "מִי", "מְדַשֵּׁן", "אֶת", "הַמְּנוֹרָה.", "מִי", "מַעֲלֶה", "אֵיבָרִים", "לַכֶּבֶשׁ", "הָרֹאשׁ", "וְהָרֶגֶל", "וּשְׁתֵּי", "הַיָּדַיִים", "הָעוֹקֶץ", "וְהָרֶגֶל", "הֶחָזֶה", "וְהַגֵּרָה", "וּשְׁתֵּי", "הַדְּפָנוֹת", "וְהַקְּרָבַיִים", "וְהַסּוֹלֶת", "וְהַחֲבִיתִּים", "וְהַיָּיִן.", "וּשְׁלֹשָׁה", "עָשָׂר", "כֹּהֲנִים", "זוֹכִין", "בוֹ.", "אָמַר", "בֶּן", "עַזַּאי", "לִפְנֵי", "רִבִּי", "עֲקִיבָה", "מִשֵּׁם", "רִבִּי", "יְהוֹשֻׁעַ", "כְּדֶרֶךְ", "הִילּוּכוֹ", "הָיָה", "קָרֵב:"]

def assigned (carriers : Nat) := 4 + carriers

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 40).take 2 = ["בֶּן", "עַזַּאי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 43).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 46).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 13 = ["מִי", "שׁוֹחֵט", "מִי", "זוֹרֵק", "מִי", "מְדַשֵּׁן", "אֶת", "הַמִּזְבֵּחַ", "הַפְּנִימִי", "מִי", "מְדַשֵּׁן", "אֶת", "הַמְּנוֹרָה."] ∧
     (words.drop 34).take 5 = ["וּשְׁלֹשָׁה", "עָשָׂר", "כֹּהֲנִים", "זוֹכִין", "בוֹ."]) ∧
    (assigned n = 13 ↔ n = 9) := by
  refine ⟨by decide, ?_⟩
  unfold assigned
  omega

theorem consequence (a : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 16).take 4 = ["מִי", "מַעֲלֶה", "אֵיבָרִים", "לַכֶּבֶשׁ"] ∧
     (words.drop 31).take 3 = ["וְהַסּוֹלֶת", "וְהַחֲבִיתִּים", "וְהַיָּיִן."] ∧
     (words.drop 39).take 13 = ["אָמַר", "בֶּן", "עַזַּאי", "לִפְנֵי", "רִבִּי", "עֲקִיבָה", "מִשֵּׁם", "רִבִּי", "יְהוֹשֻׁעַ", "כְּדֶרֶךְ", "הִילּוּכוֹ", "הָיָה", "קָרֵב:"]) ∧
    (assigned (a + 3) = 13 → a = 6 ∧ assigned (3 + a) = 13) := by
  refine ⟨by decide, ?_⟩
  unfold assigned
  omega

end Talmud.TheSecondLotAndItsAssignments
