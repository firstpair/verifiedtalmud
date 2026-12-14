import VerifiedTalmud.Catalog
/-! 1:2:6–7. One verse counts five and the other seven. The two judges’ scribes make up the difference. Count the persons present at the sanctification of the month. -/
namespace Talmud.NewMoonQuorum
open Catalog

def paragraph6 : List String := ["כָּתוב", "אֶחָד", "אוֹמֵר", "חֲמִשָּׁה", "וְכָתוב", "אַחֵר", "אוֹמֵר", "שִׁבְעָה.", "לְהָבִיא", "שְׁנֵי", "סוֹפְרֵי", "הַדַּיָינִים."]
def paragraph7 : List String := ["לֵית", "כָּאן", "עִיבּוּר", "הַחוֹדֶשׁ", "אֶלָּא", "קִידּוּשׁ", "הַחוֹדֶשׁ.", "שְׁמוּאֵל", "אָמַר.", "אֵין", "קִידּוּשׁ", "הַחוֹדֶשׁ", "פָּחוּת", "מֵעֲשָׂרָה.", "חֲבֵירִים", "מָהוּ", "לִיכָּנֵס", "לְקִידּוּשׁ", "הַחוֹדֶשׁ.", "אָמַר", "רִבִּי", "הוֹשַׁעְיָה.", "חָבֵר", "הֲוִינָא", "וְאַעֲלִי", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "לְקִידּוּשׁ", "הַחוֹדֶשׁ", "וְלִי", "נָא", "יְדַע", "אִין", "סַלְקִית", "מִימִּנְיָינָא", "אִין", "לָא.", "פְּשִׁיטָא", "דְלָא", "סְלִיק.", "לָמָּה.", "בְּגִין", "דַּהֲוָה", "חֲתָנֵהּ.", "אוֹ", "מִשּׁוּם", "שֶׁאֵין", "חֲבֵירִין", "נִכְנָסִין", "לְקִידּוּשׁ", "הַחוֹדֶשׁ.", "אָמָר", "רִבִּי", "כַּהֲנָא.", "חָבֵר", "הֲוִינָא", "וְאַעֲלִי", "רִבִּי", "תַּנְחוּם", "בַּר", "חִיָיה", "לְקִידּוּשׁ", "הַחוֹדֶשׁ", "וְסַלְקִית", "מִימִּנְיָינָא.", "הָדָא", "אָמְרָה", "שֶׁחֲבֵירִים", "נִכְנָסִין", "לְקִידּוּשׁ", "הַחוֹדֶשׁ."]

def words : List String := paragraph6 ++ paragraph7
def quorum (n : Nat) := 10 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 38).take 4 = ["שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  if p = «rabbi-tanchum-b-chiya» then decide ((words.drop 73).take 3 = ["תַּנְחוּם", "בַּר", "חִיָיה"]) else
  false

theorem textualCase (a s : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-tanchum-b-chiya» = true ∧
     (words.drop 0).take 8 = ["כָּתוב", "אֶחָד", "אוֹמֵר", "חֲמִשָּׁה", "וְכָתוב", "אַחֵר", "אוֹמֵר", "שִׁבְעָה."] ∧
     (words.drop 8).take 4 = ["לְהָבִיא", "שְׁנֵי", "סוֹפְרֵי", "הַדַּיָינִים."]) ∧
    (a = 5 → s = 2 → a + s = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-tanchum-b-chiya» = true ∧
     (words.drop 21).take 5 = ["אֵין", "קִידּוּשׁ", "הַחוֹדֶשׁ", "פָּחוּת", "מֵעֲשָׂרָה."]) ∧
    (quorum n → ¬ quorum 9 ∧ quorum (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold quorum
  omega

end Talmud.NewMoonQuorum
