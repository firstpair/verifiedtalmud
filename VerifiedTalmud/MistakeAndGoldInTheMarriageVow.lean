import VerifiedTalmud.Catalog
/-! 9:8:2. Read the final instruction in the account involving Rabbi Yishmael as ranging over both articles supplied. The test is limited to that inventory and leaves the identity of the speaker in the last line open. Hold the current mismatch fixed and compare an initial error with a change since the vow. This tests the opening rule without choosing between readings of the later incident. -/
namespace Talmud.MistakeAndGoldInTheMarriageVow
open Catalog

def words : List String := ["הלכה:", "קוֹנָם", "שֶׁאֵינִי", "נוֹשֵׂא", "אֶת", "פְּלוֹנִית", "כְּעוּרָה", "כול׳.", "עָשָׂה", "לָהּ", "עַיִן", "שֶׁלַּזָּהָב", "שֵׁן", "שֶׁלַּזָּהָב.", "כִּלְשׁוֹן", "הַזֶּה", "אָמַר", "לוֹ.", "זְכֵה", "בְּמָה", "שֶׁעָלֶיהָ."]
def context9s8p1 : List String := ["משנה:", "קוֹנָם", "שֶׁאֵינִי", "נוֹשֵׂא", "אֶת", "פְּלוֹנִית", "כְּעוּרָה", "וַהֲרֵי", "הִיא", "נָאָה", "שְׁחוֹרָה", "וַהֲרֵי", "הִיא", "לְבָנָה", "קְצָרָה", "וַהֲרֵי", "הִיא", "אֲרוּכָּה", "מוּתָּר", "לֹא", "מִפְּנֵי", "שֶׁהִיא", "כְעוּרָה", "וְנַעֲשֵׂית", "נָאָה", "שְׁחוֹרָה", "וְנַעֲשֵׂית", "לְבָנָה", "קְצָרָה", "וְנַעֲשֵׂית", "אֲרוּכָּה", "אֶלָּא", "שֶׁהַנֵּדֶר", "טָעוּת.", "מַעֲשֶׂה", "בְאֶחָד", "שֶׁנָּדַר", "מִבַּת", "אֲחוֹתוֹ", "הֲנָיָיה", "וְהִכְנִיסוּהָ", "לְבֵית", "רִבִּי", "יִשְׁמָעֵאל", "וְיִפּוּהָ.", "אָמַר", "לוֹ", "רִבִּי", "יִשְׁמָעֵאל", "בְּנִי", "לָזוֹ", "נָדַרְתַּ.", "אָמַר", "לוֹ", "לָאו", "וְהִתִּירוֹ", "רִבִּי", "יִשְׁמָעֵאל.", "בְּאוֹתָהּ", "שָׁעָה", "בָּכָה", "רִבִּי", "יִשְׁמָעֵאל", "וְאָמַר", "בְּנוֹת", "יִשְׂרָאֵל", "יָפוֹת", "הֵן", "אֶלָּא", "שֶׁהָעֲנִיּוּת", "מְנַוְולָתָן."]


inductive Item where
  | eye | tooth | other
  deriving DecidableEq
def included (item : Item) := decide (item = .eye ∨ item = .tooth)
def mistake (appliedInitially stillApplies : Bool) := !appliedInitially && !stillApplies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context9s8p1.drop 45).take 7 = ["אָמַר", "לוֹ", "רִבִּי", "יִשְׁמָעֵאל", "בְּנִי", "לָזוֹ", "נָדַרְתַּ."]) else
  false

theorem twoObjects (i : Item) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context9s8p1.drop 52).take 6 = ["אָמַר", "לוֹ", "לָאו", "וְהִתִּירוֹ", "רִבִּי", "יִשְׁמָעֵאל."] ∧
     (words.drop 8).take 6 = ["עָשָׂה", "לָהּ", "עַיִן", "שֶׁלַּזָּהָב", "שֵׁן", "שֶׁלַּזָּהָב."] ∧
     (words.drop 18).take 3 = ["זְכֵה", "בְּמָה", "שֶׁעָלֶיהָ."]) ∧
    (included i = true ↔ i ≠ .other) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem initialError (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context9s8p1.drop 31).take 3 = ["אֶלָּא", "שֶׁהַנֵּדֶר", "טָעוּת."] ∧
     (words.drop 1).take 7 = ["קוֹנָם", "שֶׁאֵינִי", "נוֹשֵׂא", "אֶת", "פְּלוֹנִית", "כְּעוּרָה", "כול׳."] ∧
     (words.drop 8).take 6 = ["עָשָׂה", "לָהּ", "עַיִן", "שֶׁלַּזָּהָב", "שֵׁן", "שֶׁלַּזָּהָב."]) ∧
    (mistake a false = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MistakeAndGoldInTheMarriageVow
