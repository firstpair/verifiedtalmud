import VerifiedTalmud.Catalog
/-! 3:4:4–7. Compare the three examples from this exchange. The sanctuary case meets the proposed condition and oaths fail it. Misuse of sacred property is the unique counterexample among the three because it is listed despite lacking karet. On the three reported cases, excluding prohibitions that admit later release gives the observed division. No test using karet alone can give it, since oaths and misuse would have identical inputs. -/
namespace Talmud.BunAndTheSlaughterhouseObjections
open Catalog

def paragraph4 : List String := ["רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָעֵי.", "וְלָמָּה", "לֹא", "מַר.", "שְׁבוּעָה", "שֶׁאוֹכַל", "מִשְּׁחִיטַת", "פְּלוֹנִי.", "אֵין", "בָּהּ", "חֵלֶב.", "בְּשׁוֹחֵט", "צְבָיִים.", "אֵין", "בָּהּ", "גִּיד", "הַנָּשֶׁה.", "בְּעוֹפוֹת.", "אֵין", "בָּהֶן", "דָּם."]
def paragraph5 : List String := ["רִבִּי", "חִינְנָה", "בָעֵי.", "וְלָמָּה", "לֹא", "מַר.", "שְׁבוּעָה", "שֶׁאוֹכַל", "מִפְּלוֹנִי", "סְתָם.", "בְּגִין", "רִבִּי", "שִׁמְעוֹן.", "וְאִין", "כְּרִבִּי", "שִׁמְעוֹן", "נִיתְנֵי.", "יוֹם", "הַכִּיפּוּרִים.", "דְּתַנֵּי", "רִבִּי", "שִׁמְעוֹן.", "תְּעַנּוּ", "אֶת", "נַפְשֹׁתֵיכֶם.", "מֵאָסוּר", "לֹו", "וְלֹא", "מִמּוּתָּר", "לוֹ.", "אֶלָּא", "שֶׁזֶּה", "בְּקָבוּעַ", "וְזֶה", "בְּעוֹלֶה", "וְיוֹרֵד."]
def paragraph6 : List String := ["הָתִיבוֹן.", "הֲרֵי", "טוּמְאַת", "מִקְדָּשׁ", "וָקֳדָשָׁיו", "שֶׁהוּא", "בְעוֹלֶה", "וְיוֹרֵד", "וְתַנֵּי", "תַנָּא.", "לֹא", "אֲתִינָן", "מִיתְנֵי", "אֶלָּא", "דְבָרִים", "שֶׁהֵן", "חִיּוּב", "כָּרֵת.", "שְׁבוּעוֹת", "אֵין", "בָּהֶן", "כָּרֵת."]
def paragraph7 : List String := ["הָתִיבוֹן.", "הֲרֵי", "מְעִילָה", "אֵין", "בָּהּ", "כָּרֵת", "וְתַנֵּי.", "לֹא", "אֲתִינָן", "מִיתְנֵי", "אֶלָּא", "דְבָרִים", "שֶׁאֵין", "לָהֶן", "הֵיתֵר", "אַחַר", "אִיסּוּרָן.", "שְׁבוּעוֹת", "יֵשׁ", "לָהֶן", "הֵיתֵר", "אַחַר", "אִיסּוּרָן.", "הָדָא", "אָמְרָה", "שֶׁאֵין", "אָבוֹת", "מְלָאכוֹת", "בְּיוֹם", "הַכִּיפּוּרִים.", "אִילּוּ", "מִי", "שֶׁעָשָׂה", "כולָּם", "בְּהֶעֱלֵם", "אֶחָד", "כְּלוּם", "חַיָיב", "אֶלָּא", "אַחַת", "עַל", "כּוּלָּן.", "אִילּוּ", "מִי", "שֶׁעָשָׂה", "כָל", "אַחַת", "בִּפְנֵי", "עַצְמָהּ", "שֶׁמָּא", "אֵינוֹ", "חַיָיב", "עַל", "כָּל", "אַחַת", "וְאַחַת."]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
inductive CaseName where
 | oath | sanctuary | misuse
 deriving DecidableEq
def karet (c : CaseName) := c == .sanctuary
def listed (c : CaseName) := c != .oath
def releasable (c : CaseName) := c == .oath

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 0).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 2 = ["רִבִּי", "שִׁמְעוֹן."]) else
  false

theorem textualCase (c : CaseName) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 62).take 7 = ["הֲרֵי", "טוּמְאַת", "מִקְדָּשׁ", "וָקֳדָשָׁיו", "שֶׁהוּא", "בְעוֹלֶה", "וְיוֹרֵד"] ∧
     (words.drop 79).take 4 = ["שְׁבוּעוֹת", "אֵין", "בָּהֶן", "כָּרֵת."] ∧
     (words.drop 84).take 6 = ["הֲרֵי", "מְעִילָה", "אֵין", "בָּהּ", "כָּרֵת", "וְתַנֵּי."]) ∧
    (listed c ≠ karet c ↔ c = .misuse) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 90).take 10 = ["לֹא", "אֲתִינָן", "מִיתְנֵי", "אֶלָּא", "דְבָרִים", "שֶׁאֵין", "לָהֶן", "הֵיתֵר", "אַחַר", "אִיסּוּרָן."] ∧
     (words.drop 100).take 6 = ["שְׁבוּעוֹת", "יֵשׁ", "לָהֶן", "הֵיתֵר", "אַחַר", "אִיסּוּרָן."] ∧
     (words.drop 84).take 6 = ["הֲרֵי", "מְעִילָה", "אֵין", "בָּהּ", "כָּרֵת", "וְתַנֵּי."]) ∧
    ((∀ c, listed c = !(releasable c)) ∧ ¬ ∃ f : Bool → Bool, ∀ c, f (karet c) = listed c) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro c; cases c <;> decide
  · rintro ⟨f,h⟩; have e := (h .oath).symm.trans (h .misuse); contradiction

end Talmud.BunAndTheSlaughterhouseObjections
