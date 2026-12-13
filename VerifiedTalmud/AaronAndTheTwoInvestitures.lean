import VerifiedTalmud.Catalog
/-! 1:1:9. Compare the two accounts of Moses bringing Aaron and his sons forward. The opening six words agree in their consonants. Their pointing differs on Aaron’s name, and the next verb changes. The washing precedes both references to tunics. Read the example as locally indispensable but dispensable in later generations. Only the converse fails under that assignment. The additional bracketed wording therefore matters. -/
namespace Talmud.AaronAndTheTwoInvestitures
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "אָמַר.", "עֲשִׂירִית", "הָאֵיפָה", "וּמִכְנָסַיִים", "מְעַכְּבִין.", "מַה", "טַעֲמָא.", "זֶה", "וָזֶה", "עֲשִׂיָּיה.", "אָמַר", "רִבִּי", "חֲנִינָה.", "וְעָשִׂיתָ", "לְאַהֲרֹן", "וּלְבָנָיו", "כָּכָה.", "כָּל", "הָאָמוּר", "בַפָּרָשָׁה", "מְעַכֵּב.", "וְאַתְיָיא", "כַּיי", "דָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "בְשֵׁם", "רִבִּי", "יוֹנָתָן.", "זֶה", "הַדָּבָר", "וְזֶה", "הַדָּבָר.", "אֲפִילוּ", "קְרִיַית", "הַפָּרָשָׁה", "מְעַכֶּבֶת.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "כָּל", "הַמְעַכֵּב", "לַדּוֹרוֹת", "מְעַכֵּב", "כָּאן.", "[וְכָל", "שֶׁאֵין", "מְעַכֵּב", "לַדּוֹרוֹת", "אֵינוֹ", "מְעַכֵּב", "כָּאן].", "מָה", "אִית", "לָךְ.", "סְמִיכָה", "וּשְׁיֵרֵי", "דָמִים", "שֶׁאֵינָן", "מְעַכְּבִין", "לַדּוֹרוֹת", "מְעַכְּבִין", "כְּאן.", "אָמַר", "רִבִּי", "חֲנִינָה.", "צִיץ", "וּמִצְנַפְתּוֹ", "שֶׁלְאַהֲרֹן", "קוֹדֵם", "לָאַבְנִיטָן", "שֶׁלְבָּנִים.", "יְהוּדָה", "בְּרִיבִי", "אוֹמֵר.", "וְחָגַרְתָּ", "אוֹתָם", "אַבְנֵט", "אַהֲרֹן", "וּבָנָיו.", "אָמַר", "רִבִּי", "אִידִי.", "הָדָא", "דְאַתְּ", "אָמַר", "לְמִצְוָה.", "אֲבָל", "לְצִיווּי", "וַיַּקְרֵב", "מֹשֶׁה", "אֶת", "אַהֲרֹן", "וְאֶת", "בָּנָיו", "וַיִּרְחַץ", "אוֹתָם", "בַּמָּיִם.", "וְאַחַר", "כָּךְ", "וַיִּתֵּן", "עָלָיו", "אֶת", "הַכֻּתֹּנֶת.", "וְאַחַר", "כָּךְ", "וַיַּקְרֵב", "מֹשֶׁה", "אֶת", "אַהֲרן", "וְאֶת", "בָּנָיו", "וַיַּלְבִּישֵׁם", "כֻּתֳּנֹת."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def acts := [(words.drop 101).take 3,(words.drop 106).take 4,(words.drop 118).take 2]
def firstMention : List Nat := [101, 106, 118]
def participants := [(words.drop 95).take 7, (words.drop 112).take 7]

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 84).take 1 = ["אַהֲרֹן"]) else
  if p = «moses» then decide ((words.drop 96).take 1 = ["מֹשֶׁה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 101).take 3 = ["וַיִּרְחַץ", "אוֹתָם", "בַּמָּיִם."] ∧
     (words.drop 106).take 4 = ["וַיִּתֵּן", "עָלָיו", "אֶת", "הַכֻּתֹּנֶת."] ∧
     (words.drop 118).take 2 = ["וַיַּלְבִּישֵׁם", "כֻּתֳּנֹת."]) ∧
    (firstMention.Pairwise (· < ·) ∧ (participants.map (fun row => (row.take 6).map letters)).eraseDups.length = 1 ∧ (participants.map (fun row => row[3]?)).eraseDups.length = 2 ∧ (participants.map (fun row => row[6]?)).eraseDups.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (later here : Prop) :
    (inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 46).take 5 = ["כָּל", "הַמְעַכֵּב", "לַדּוֹרוֹת", "מְעַכֵּב", "כָּאן."] ∧
     (words.drop 61).take 3 = ["סְמִיכָה", "וּשְׁיֵרֵי", "דָמִים"] ∧
     (words.drop 64).take 5 = ["שֶׁאֵינָן", "מְעַכְּבִין", "לַדּוֹרוֹת", "מְעַכְּבִין", "כְּאן."]) ∧
    (((later → here) ∧ ¬ (here → later)) ↔ here ∧ ¬ later) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; by_cases hh : here
    · exact ⟨hh, fun l => h.2 (fun _ => l)⟩
    · exact (h.2 (fun x => (hh x).elim)).elim
  · rintro ⟨h,n⟩; exact ⟨fun _ => h, fun f => n (f h)⟩

end Talmud.AaronAndTheTwoInvestitures
