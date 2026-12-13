import VerifiedTalmud.Catalog
/-! 3:10:3. Treat hearing as participation for the clause one does not say. The first group says the beginning and needs the ending. In the example used by Rabbi Ḥiyya bar Abba, the two groups recite complementary clauses. Mutual hearing completes both. -/
namespace Talmud.HallelDividedResponse
open Catalog

def words : List String := ["רִבִּי", "זְעוּרָה", "בָעֵי", "קוֹמֵי", "רִבִּי", "אַבָּהוּ.", "מַה", "נַעֲנֵי.", "אֲמַר", "לֵיהּ", "[רִבִּי", "אַ]בָּא", "כִּיפָה", "(קוֹמָךְ)", "[קוֹמִי].", "רִבִּי", "יוֹנָה", "עֲנִי", "הָכֵין", "וְהָכֵין.", "רִבִּי", "לִיעֶזֶר", "לָא", "עֲנִי", "הָכֵין", "וְהָכֵין.", "רַב", "בְּשֵׁם", "רַב", "אַבָּא", "בַּר", "חָנָה", "בְשֵׁם", "רַב.", "וְהוּא", "שֶׁעָנָה", "רָאשֵׁי", "פְרָקִים.", "רִבִּי", "זְעוּרָה", "בָעֵי.", "וְהַיי", "לֵין", "אִינּוּן", "רָאשֵׁי", "פְרָקִים.", "הַלְלוּיָהּ", "הַלְלוּ", "עַבְדֵי", "י׳י", "הַלְלוּ", "אֶת", "שֵׁם", "י׳י.", "בְּעוֹן", "קוֹמֵי", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "מְנַיִין", "אִם", "שָׁמַע", "וְלֹא", "עָנָה", "יָצָא.", "אַמַר", "לוֹן.", "מִן", "מַה", "דַאֲנָן", "חַמְיָין", "רַבָּנִין", "רַבְרְבַיָיא", "קַיימִין", "בְּצִיבּוּרָא", "וְאִילֵּין", "אָמְרִין", "בָּרוּךְ", "הַבָּא.", "וְאִילֵּין", "אָמְרִין.", "בְּשֵׁם", "י׳י.", "וְאֵילוּ", "וָאֵילּוּ", "יוֹצְאִין", "יְדֵי", "חוֹבָתָן."]

def full (partOne partTwo heardOne heardTwo : Bool) := (partOne || heardOne) && (partTwo || heardTwo)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 4).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  if p = «rabbi-yonah» then decide ((words.drop 15).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 56).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא."]) else
  false

theorem textualCase (heardFirst heardSecond : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 60).take 6 = ["מְנַיִין", "אִם", "שָׁמַע", "וְלֹא", "עָנָה", "יָצָא."] ∧
     (words.drop 76).take 4 = ["וְאִילֵּין", "אָמְרִין", "בָּרוּךְ", "הַבָּא."]) ∧
    (full true false heardFirst heardSecond = true ↔ heardSecond = true) := by
  refine ⟨by decide, ?_⟩
  cases heardFirst <;> cases heardSecond <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 80).take 4 = ["וְאִילֵּין", "אָמְרִין.", "בְּשֵׁם", "י׳י."] ∧
     (words.drop 84).take 5 = ["וְאֵילוּ", "וָאֵילּוּ", "יוֹצְאִין", "יְדֵי", "חוֹבָתָן."]) ∧
    ((full true false false b = true ∧ full false true a false = true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HallelDividedResponse
