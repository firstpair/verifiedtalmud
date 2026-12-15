import VerifiedTalmud.Catalog
/-! 1:2:9–10. On the first tradition two of the Synhedrion testify before the rest. A court of twenty-three is assumed (capital cases); twenty-one remain as judges. The flags mark that the judge knows the facts and that his testimony is needed by the claimant. A witness cannot be a judge, so when his testimony was needed Rav Huna recused himself and testified before another court, as Rebbi Samuel bar Rav Isaac suggested. -/
namespace Talmud.SanhedrinWitnessesAndRavHunasRecusal
open Catalog

def paragraph9 : List String := ["תַּנֵּי", "סַנְהֶדְרִין", "שֶׁרָאוּ", "אֶת", "הַהוֹרֵג.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "שְׁנַיִם", "נַעֲשִׂין", "עֵדִים", "וּמְעִידִין", "בִּפְנֵי", "הַשְּׁאָר.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "כּוּלָּן", "עֵדִים", "וּמְעִידִין", "בִּפְנֵי", "אֲחֵרִים.", "רִבִּי", "יְהוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "זְעִירָה.", "כְּשֵׁם", "שֶׁחוֹלְקִין", "כָּאן", "כָּךְ", "חוֹלְקִין", "בְּעֵדוּת", "הַחוֹדֶשׁ."]
def paragraph10 : List String := ["וִיקוּם", "חַד", "וִיתִיב", "חַד", "וִיקוּם", "חַד", "וִיתִיב", "חַד.", "שַׁנְיָיא", "הִיא", "שֶׁאֵין", "הָעֵד", "נַעֲשֶׂה", "דַיָין.", "רַב", "הוּנָא", "הֲוָה", "יְדַע", "שַׂהֲדוּ", "לְחַד", "בַּר", "נַשׁ.", "אֲזַל", "בָּעֵי", "מֵידוֹן", "קוֹמֵיהּ", "וְכָפַר", "בֵּיהּ.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "בְּגִין", "דְּאַתְּ", "יְדַע", "דְּרִבִּי", "הוּנָא", "אִינְשָׁא", "רַבָּה", "אַתְּ", "כְּפַר", "בֵּיהּ.", "מָהוּ", "דְיֵיזִיל", "וְיִסְהוֹד", "עֲלָךְ", "קוֹמֵי", "בֵית", "דִּין", "חוֹרוֹן.", "אֲמַר", "לֵיהּ", "רַב", "הוּנָא.", "וְעָבְדִין", "כֵּן.", "אֲמַר", "לֵיהּ.", "אִין.", "וְשָׁרָא", "רַב", "הוּנָא", "גַרְמֵיהּ", "מִן", "הַהוּא", "דִינִא", "וַאֲזַל", "וְאַסְהִיד", "קוֹמֵי", "בֵית", "דִּין", "חוֹרוֹן."]

def words : List String := paragraph9 ++ paragraph10
abbrev judgesLeft (members witnesses : Nat) : Nat := members - witnesses
abbrev mayJudge (knowsFacts testimonyNeeded : Bool) : Bool := !(knowsFacts && testimonyNeeded)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 22).take 4 = ["רִבִּי", "יְהוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rav-zera» then decide ((words.drop 27).take 2 = ["רִבִּי", "זְעִירָה."]) else
  if p = «rav-huna» then decide ((words.drop 50).take 2 = ["רַב", "הוּנָא"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 65).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  false

theorem textualCase (m w : Nat) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 8).take 5 = ["שְׁנַיִם", "נַעֲשִׂין", "עֵדִים", "וּמְעִידִין", "בִּפְנֵי"]) ∧
    (m = 23 → w = 2 → judgesLeft m w = 21) := by
  refine ⟨by decide, ?_⟩
  unfold judgesLeft
  omega

theorem consequence (k : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 97).take 7 = ["וְשָׁרָא", "רַב", "הוּנָא", "גַרְמֵיהּ", "מִן", "הַהוּא", "דִינִא"]) ∧
    (mayJudge k true = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SanhedrinWitnessesAndRavHunasRecusal
