import VerifiedTalmud.Catalog
/-! 8:1:4. Follow the attributions printed here with the intentions fixed. The two tests disagree on food or wood proceeds exactly when payment preceded taking possession. In this reconstruction of the passage, reversing the two acts changes the proceeds only on the view that the money effects acquisition. -/
namespace Talmud.MoneyAndPossessionInSheviit
open Catalog

def words : List String := ["נִיחָא", "חוּמְרֵי", "אָדָם", "וְחוּמְרֵי", "בְהֵמָה.", "שֶׁאָסוּר", "לְשׁוֹלְקָן.", "תַּנֵּי", "הַמּוֹכֵר", "מוֹכֵר", "לְאוֹכְלִין", "וְהַלּוֹקֵחַ", "לוֹקֵחַ", "לְעֵצִים", "לֹא", "הַכֹּל", "מִמֶּנּוּ.", "הַמּוֹכֵר", "מוֹכֵר", "לְאוֹכְלִין", "וְהַלּוֹקֵחַ", "לוֹקֵחַ", "לְאוֹכְלִין", "וְחִישֵּׁב", "עֲלֵיהֶן", "לְעֵצִים", "לֹא", "הַכֹּל", "מִמֶּנּוּ.", "הַמּוֹכֵר", "מוֹכֵר", "לְעֵצִים", "וְהַלּוֹקֵחַ", "לְאוֹכְלִין", "וְחִישֵּׁב", "עֲלֵיהֶן", "לְעֵצִים.", "מַה", "נָן", "קַיָימִין", "אִם", "בְּשֶׁנָּתַן", "לוֹ", "מָעוֹת", "וְאַחַר", "כָּךְ", "מָשַׁךְ", "דְּמֵי", "עֵצִים", "נָתַן", "לוֹ.", "אִם", "בְּשֶׁמָּשַׁךְ", "וְאַחַר", "כָּךְ", "נָתַן", "לוֹ", "מָעוֹת", "דְּמֵי", "אוֹכְלִין", "נָתַן", "לוֹ.", "אֶלָּא", "כִּי", "נָן", "קַיָימִין", "בְּשֶׁנָּתַן", "לוֹ", "מָעוֹת", "וְאַחַר", "כָּךְ", "מָשַׁךְ", "תַּפְלוּגְתָא", "דְּרִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "דּוּ", "אָמַר", "אֵין", "הַמָּעוֹת", "קוֹנִין", "דְּבַר", "תּוֹרָה", "דְּמֵי", "אוֹכְלִין", "נָתַן", "לוֹ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הַמָּעוֹת", "קוֹנִין", "דְּבַר", "תּוֹרָה", "דְּמֵי", "עֵצִים", "נָתַן", "לוֹ.", "הַמּוֹכֵר", "מוֹכֵר", "לְעֵצִים", "וְהַלּוֹקֵחַ", "לוֹקֵחַ", "לְאוֹכְלִין."]

def woodPrice (moneyFirst moneyAcquires : Bool) := moneyFirst && moneyAcquires

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 73).take 2 = ["דְּרִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 96).take 4 = ["דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (early : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 85).take 9 = ["אֵין", "הַמָּעוֹת", "קוֹנִין", "דְּבַר", "תּוֹרָה", "דְּמֵי", "אוֹכְלִין", "נָתַן", "לוֹ."] ∧
     (words.drop 100).take 8 = ["הַמָּעוֹת", "קוֹנִין", "דְּבַר", "תּוֹרָה", "דְּמֵי", "עֵצִים", "נָתַן", "לוֹ."]) ∧
    (woodPrice early true ≠ woodPrice early false ↔ early = true) := by
  refine ⟨by decide, ?_⟩
  cases early <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 51).take 11 = ["אִם", "בְּשֶׁמָּשַׁךְ", "וְאַחַר", "כָּךְ", "נָתַן", "לוֹ", "מָעוֹת", "דְּמֵי", "אוֹכְלִין", "נָתַן", "לוֹ."] ∧
     (words.drop 41).take 6 = ["בְּשֶׁנָּתַן", "לוֹ", "מָעוֹת", "וְאַחַר", "כָּךְ", "מָשַׁךְ"]) ∧
    (woodPrice true m ≠ woodPrice false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MoneyAndPossessionInSheviit
