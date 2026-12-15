import VerifiedTalmud.Catalog
/-! 2:3:7. In Yose ben Shaul’s narrative the visitor upstairs is in a position to observe what the husband misses. The final pair places the warning after waking and the expressed wish to eat. No claim about subsequent consumption is needed. -/
namespace Talmud.TheWitnessInTheUpperRoom
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בֶּן", "שָׁאוּל", "מִשְׁתָּעֵי", "אָהֵן", "עוֹבְדָא.", "עוֹבְדְא", "הֲוָה", "אִיתָא", "חָדָא", "דַהֲוָות", "רַחֲמָה", "מִצְוָותָא", "וּבַעֲלָהּ", "שָׂנָא", "מִצְוָותָא.", "אֲתַא", "חַד", "מִסְכֵּן", "וִיהָבַת", "קוֹמוֹי", "וַאֲכַל.", "אַרְגִּישַׁת", "בְּבַעֲלָהּ.", "אִיסְלִיק", "וּטְמָרָתֵיהּ", "בְּעִילִיתֵיהּ.", "תָּבַת", "קוֹמֵי", "בַעֲלָהּ", "וַאֲכַל", "וּדְמָךְ", "לֵיהּ.", "אֲתַא", "חִיוָא", "וַאֲכַל", "מִן", "קוֹמוֹי.", "קָם", "בַּעֲלָהּ", "מִן", "שִׁינִּתֵיהּ", "וּבְעָא", "מֵיכוּל.", "שָׁרֵי", "הַהוּא", "דְעִילִיתָה", "מַלּוּלֵי.", "הָדָא", "אָמְרָה.", "יָשֵׁן", "מוּתָּר.", "כְּרִיךְ", "הֲוָה.", "וְאֵינוֹ", "אָסוּר", "מִשּׁוּם", "יִיחוּד.", "כִּי", "נִיאֵפוּ", "וְדָם", "בִּידֵיהֶם.", "מִכֵּיוָן", "דְּלָא", "הֲוָה", "חֲשִׁיד", "עַל", "דָּא", "לָא", "חֲשִׁיד", "עַל", "דָּא."]

inductive Event where | sleep | snake | waking | warning deriving DecidableEq
abbrev sequence := [Event.sleep,.snake,.waking,.warning]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yossi-b-shaul» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "שָׁאוּל"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     (words.drop 31).take 3 = ["וַאֲכַל", "וּדְמָךְ", "לֵיהּ."] ∧
     (words.drop 34).take 5 = ["אֲתַא", "חִיוָא", "וַאֲכַל", "מִן", "קוֹמוֹי."]) ∧
    (sequence.take 3 = [.sleep,.snake,.waking]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     (words.drop 39).take 6 = ["קָם", "בַּעֲלָהּ", "מִן", "שִׁינִּתֵיהּ", "וּבְעָא", "מֵיכוּל."] ∧
     (words.drop 45).take 4 = ["שָׁרֵי", "הַהוּא", "דְעִילִיתָה", "מַלּוּלֵי."]) ∧
    (sequence.drop 2 = [.waking,.warning] ∧ sequence.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWitnessInTheUpperRoom
