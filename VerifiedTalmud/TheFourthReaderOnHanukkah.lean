import VerifiedTalmud.Catalog
/-! 4:1:13. Rabbi Yitzḥak and the report transmitted by Rabbi Pinḥas reverse the allocation between New Moon and Hanukkah. The sum and the two-reader margin recover exactly those alternatives. A seven-reader service needs three further readers beyond either weekday split. The presence of a fourth reader cannot by itself isolate New Moon as the reason on Shabbat. -/
namespace Talmud.TheFourthReaderOnHanukkah
open Catalog

def words : List String := ["יִצְחָק", "סְחוֹרָה", "שָׁאַל", "לְרִבִּי", "יִצְחָק.", "רֹאשׁ", "חוֹדֶשׁ", "שֶׁחָל", "לִהְיוֹת", "בַּחֲנוּכָּה", "בַּמֶּה", "קוֹרִין.", "אָמַר", "לֵיהּ.", "קוֹרִין", "שְׁלֹשָׁה", "בְרֹאשׁ", "חוֹדֶשׁ", "וְאֶחָד", "בַּחֲנוּכָּה.", "רִבִּי", "פִינְחָס", "רִבִּי", "סִימוֹן", "רִבִּי", "אַבָּא", "בַּר", "זְמִינָא", "מַטֵּי", "בָהּ", "בְּשֵׁם", "רִבִּי", "אֶבְדַּוּמָא", "דְחֵיפָה.", "קוֹרִין", "שְׁלֹשָׁה", "בַּחֲנוּכָּה", "וְאֶחָד", "בְּרֹאשׁ", "חוֹדֶשׁ.", "לְהוֹדִיעָךְ", "שֶׁלֹּא", "בָא", "הָרְבִיעִי", "אֶלָּא", "מַחְמַת", "רֹאשׁ", "חוֹדֶשׁ.", "בַּר", "שֶׁלֶמְיָה", "סַפְרָא", "שָׂאַל", "לְרִבִּי", "מָנָא.", "הַגַּע", "עַצְמָךְ", "שֶׁחָל", "רֹאשׁ", "חוֹדֶשׁ", "שֶׁלְחֲנוּכָּה", "לִהְיוֹת", "בַּשַּׁבָּת.", "וְלָא", "שִׁבְעָה", "קְּרוּיִין", "אִינּוּן.", "אִית", "לָךְ", "מֵימַר", "שֶׁלֹּא", "בָא", "הָרְבִיעִי", "אֶלָּא", "מַחְמַת", "רֹאשׁ", "חוֹדֶשׁ.", "אָמַר", "לֵיהּ.", "וְהָדָא", "שְׁאִילְתֵּיהּ", "דְּסַפָּר."]

def splits (moon feast : Nat) := (moon = 3 ∧ feast = 1) ∨ (moon = 1 ∧ feast = 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 3).take 2 = ["לְרִבִּי", "יִצְחָק."]) else
  if p = «rabbi-pinchas» then decide ((words.drop 20).take 2 = ["רִבִּי", "פִינְחָס"]) else
  false

theorem textualCase (m h : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 14).take 6 = ["קוֹרִין", "שְׁלֹשָׁה", "בְרֹאשׁ", "חוֹדֶשׁ", "וְאֶחָד", "בַּחֲנוּכָּה."] ∧
     (words.drop 34).take 6 = ["קוֹרִין", "שְׁלֹשָׁה", "בַּחֲנוּכָּה", "וְאֶחָד", "בְּרֹאשׁ", "חוֹדֶשׁ."]) ∧
    (splits m h ↔ m + h = 4 ∧ (m = h + 2 ∨ h = m + 2)) := by
  refine ⟨by decide, ?_⟩
  unfold splits
  omega

theorem consequence (m h n : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 62).take 4 = ["וְלָא", "שִׁבְעָה", "קְּרוּיִין", "אִינּוּן."]) ∧
    (splits m h → (m + h + n = 7 ↔ n = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold splits
  omega

end Talmud.TheFourthReaderOnHanukkah
