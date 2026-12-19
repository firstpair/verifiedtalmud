import VerifiedTalmud.Catalog
/-! 4:7:3. Model identification and deliberate address as independent. Both proposed reasons for exemption agree if these facts coincide. Under the passage’s assumption that pairing establishes knowledge, only missing intent can still explain the exemption. -/
namespace Talmud.CallingWitnessesInPairs
open Catalog

def words : List String := ["לָמָּה.", "מִשּׁוּם", "שֶׁאֵינוֹ", "יוֹדֵעַ", "בָּהֶן", "אוֹ", "מִשּׁוּם", "שֶׁאֵין", "מִתְכַּוֵּין", "לָהֶן.", "מַה", "נְפַק", "מִבֵּינֵיהוֹן.", "מִשְׁכֵּן", "שְׁנַיִם", "שְׁנַיִם.", "אִין", "תֵּימַר", "מִשּׁוּם", "שֶׁאֵינוֹ", "יוֹדֵעַ", "בָּהֶן.", "יוֹדֵעַ", "בָּהֶן.", "הֲוֵי", "לֵית", "טַעֲמָא", "דְלָא", "מִשּׁוּם", "שֶׁאֵין", "מִתְכַּוֵּין", "לָהֶן."]

def context4s7p1 : List String := ["משנה:", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "אִם", "לֹא", "תָבוֹאוּ", "וּתְעִידוּנִי", "שֶׁאָמַר", "אִישׁ", "פְּלוֹנִי", "לִיתֶּן", "לִי", "מָאתַיִם", "זוּז", "וְלֹא", "נָתַן", "לִי", "הֲרֵי", "אֵילּוּ", "פְטוּרִים", "שֶׁאֵין", "חַיָיבִין", "אֶלָּא", "עַל", "שְׁבוּעַת", "מָמוֹן", "כַּפִּקָּדוֹן:", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "כְּשֶׁתֵּדְעוּן", "לִי", "עֵדוּת", "שֶׁתָּבוֹאוּ", "וּתְעִידוּנִי", "הֲרֵי", "אֵילּוּ", "פְטוּרִים", "מִפְּנֵי", "שֶׁקָּדְמָה", "שְׁבוּעָה", "לָעֵדוּת:", "עָמַד", "בְּבֵית", "הַכְּנֶסֶת", "וְאָמַר", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "שֶׁאִם", "אַתֶּם", "יוֹדְעִים", "לִי", "עֵדוּת", "שֶׁתָּבוֹאוּ", "וּתְעִידוּנִי", "הֲרֵי", "אֵילּוּ", "פְטוּרִין:"]
def exempt (knowledgeTest knows intends : Bool) := if knowledgeTest then !knows else !intends

theorem textualCase (k i : Bool) :
    ((words.drop 1).take 9 = ["מִשּׁוּם", "שֶׁאֵינוֹ", "יוֹדֵעַ", "בָּהֶן", "אוֹ", "מִשּׁוּם", "שֶׁאֵין", "מִתְכַּוֵּין", "לָהֶן."] ∧
     (words.drop 10).take 3 = ["מַה", "נְפַק", "מִבֵּינֵיהוֹן."]) ∧
    (((context4s7p1.drop 43).take 7 = ["עָמַד", "בְּבֵית", "הַכְּנֶסֶת", "וְאָמַר", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם"] ∧ (context4s7p1.drop 55).take 5 = ["שֶׁתָּבוֹאוּ", "וּתְעִידוּנִי", "הֲרֵי", "אֵילּוּ", "פְטוּרִין:"]) ∧ (exempt true k i ≠ exempt false k i ↔ k ≠ i)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 13).take 3 = ["מִשְׁכֵּן", "שְׁנַיִם", "שְׁנַיִם."] ∧
     (words.drop 20).take 2 = ["יוֹדֵעַ", "בָּהֶן."] ∧
     (words.drop 24).take 8 = ["הֲוֵי", "לֵית", "טַעֲמָא", "דְלָא", "מִשּׁוּם", "שֶׁאֵין", "מִתְכַּוֵּין", "לָהֶן."]) ∧
    (((context4s7p1.drop 43).take 7 = ["עָמַד", "בְּבֵית", "הַכְּנֶסֶת", "וְאָמַר", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם"] ∧ (context4s7p1.drop 55).take 5 = ["שֶׁתָּבוֹאוּ", "וּתְעִידוּנִי", "הֲרֵי", "אֵילּוּ", "פְטוּרִין:"]) ∧ ((exempt true true i = false ∧ exempt false true i = true) ↔ i = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.CallingWitnessesInPairs
