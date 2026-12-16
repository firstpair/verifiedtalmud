import VerifiedTalmud.Catalog
/-! 8:3:9. In Rabbi Yose ben Shaul’s account the guest sees what happened and addresses the husband. Model the warning as the conjunction of observation and speech. Hold the awakening fixed. The guest must have seen the event as well as spoken. No practical rule about food is inferred. -/
namespace Talmud.TheWitnessOnTheUpperFloor
open Catalog

def words : List String := ["וְרִבִּי", "יוֹסֵי", "בֶּן", "שָׁאוּל", "מִשְׁתָּעֵי", "אֲהֵן", "עוּבְדָּא.", "חַד", "אִיתְתָא", "הֲווֹ", "רַחְמָא", "מִצְוָותָא", "סַגִּי.", "חַד", "זְמָן", "סְלָק", "גַּבָּהּ", "חַד", "מִיסְכֵּן", "יְהָבַת", "קוֹמוֹי", "מֵיכֻל.", "מִי", "אָכַל", "אַרְגְּשָׁת", "בַּעֲלָהּ", "אִיסְלַק", "יְהָבְתֵיהּ", "גַּו", "עִילִיתָה.", "יְהָבַת", "קוֹמוֹי", "בַּעֲלָהּ", "דְיֵיכוּל.", "אָכַל", "נָם", "וְדָמַךְ", "לֵיהּ.", "אָתָא", "חִיוְיָא", "אָכַל", "מִן", "מַה", "דַהֲוָה", "קוֹמוֹי", "וְהֲוָה", "מִסְתַּכֵּל", "בֵּיהּ.", "מִן", "דְּאִיתְעָר", "קָם", "בָּעֵי", "מֵיכַל", "מִן", "מַה", "דַהֲוָה", "קוֹמוֹי", "שָׁרֵי", "הַהוּא", "דְעִילִיתָא", "מַלּוּלֵי", "בֵּיהּ.", "הָדָא", "אָמְרָה", "יָשֵׁן", "מוּתָּר.", "בָּרִיר", "הֲוָה.", "וְאֵין", "אָסוּר", "מִשּׁוּם", "יִיחוּד.", "מִכֵּיוָן", "דְּלָא", "חָשִׁיד", "עַל", "הָדָא", "לֹא", "חָשִיד", "עַל", "הָדָא.", "כִּי", "נִאֵפוּ", "וְדָם", "בִּידֵיהֶם."]

abbrev warning104 (saw speaks : Bool) := saw && speaks

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yossi-b-shaul» then decide ((words.drop 0).take 4 = ["וְרִבִּי", "יוֹסֵי", "בֶּן", "שָׁאוּל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     (words.drop 27).take 3 = ["יְהָבְתֵיהּ", "גַּו", "עִילִיתָה."] ∧
     (words.drop 38).take 10 = ["אָתָא", "חִיוְיָא", "אָכַל", "מִן", "מַה", "דַהֲוָה", "קוֹמוֹי", "וְהֲוָה", "מִסְתַּכֵּל", "בֵּיהּ."] ∧
     (words.drop 57).take 5 = ["שָׁרֵי", "הַהוּא", "דְעִילִיתָא", "מַלּוּלֵי", "בֵּיהּ."]) ∧
    (warning104 true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v s : Bool) :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     (words.drop 34).take 4 = ["אָכַל", "נָם", "וְדָמַךְ", "לֵיהּ."] ∧
     (words.drop 48).take 2 = ["מִן", "דְּאִיתְעָר"] ∧
     (words.drop 57).take 5 = ["שָׁרֵי", "הַהוּא", "דְעִילִיתָא", "מַלּוּלֵי", "בֵּיהּ."]) ∧
    (warning104 v s = true → v = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

end Talmud.TheWitnessOnTheUpperFloor
