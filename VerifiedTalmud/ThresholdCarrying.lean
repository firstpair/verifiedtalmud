import VerifiedTalmud.Catalog
/-! 1:1:13. The flag marks a transfer completed in one act. Ben Azzai exempts even when the transfer is done in one act. -/
namespace Talmud.ThresholdCarrying
open Catalog

def words : List String := ["מַתְנִיתָא", "מְסַיְיעָא", "לְדֵין", "וּמַתְנִיתָא", "מְסַיְיעָא", "לְדֵין.", "מַתְנִיתָא", "מְסַיְיעָא", "לְרַב", "הוּנָא.", "הָיָה", "עוֹמֵד", "בִּרְשׁוּת", "הָרַבִּים", "וְזָרַק", "לְדִיר", "אוֹ", "לְסַהַר", "דֶּרֶךְ", "כַּרְמְלִית", "חַיָיב.", "וְאִם", "הוֹצִיא", "פָטוּר.", "מַתְנִיתָא", "מְסַיְיעָא", "לְרַב", "יְהוּדָה.", "הַמּוֹצִיא", "אוֹכְלִין", "וּנְתָנָן", "עַל", "הָאַסְקוּפָּה", "בֵּין", "שֶׁחָזַר", "וְהוֹצִיאָן", "בֵּין", "שֶׁהוֹצִיאָן", "אַחֵר", "פָּטוּר.", "שֶׁלֹּא", "עָשָׂה", "מְלַאכְתָּן", "בְּבַת", "אַחַת.", "הָא", "אִם", "עָשָׂה", "מְלַאכְתָּן", "בְּבַת", "אַחַת", "חַיָיב.", "בֶּן", "עַזַּאי", "אוֹמֵר.", "אֲפִילוּ", "עָשָׂה", "מְלַאכְתּוֹ", "בַת", "אַחַת", "פָּטוּר.", "וְהָא", "תַנִּינָן.", "רִבִּי", "מֵאִיר", "אוֹמֵר.", "אִם", "הָיְתָה", "שַׁבָּת", "וְהוֹצִיאוֹ.", "וְאָמְרוּ", "לוֹ.", "אֵינוֹ", "הַשֵּׁם.", "שֶׁזֶּה", "חַיָיב", "מִשּׁוּם", "מְהַלֵּךְ", "וְזֶה", "חַיָיב", "מִשּׁוּם", "מֵנִיחַ.", "עַל", "דַּעְתֵּיהּ", "דְּרַב", "הוּנָא", "דְּלֹא", "כְבֶן", "עַזַּאי.", "עַל", "דַּעְתֵּיהּ", "דְּרַב", "יְהוּדָה", "דְּלֹא", "כְבֶן", "עַזַּאי", "וּדְלֹא", "כְרַבָּנִן.", "אָמַר", "רִבִּי", "חִינְנָא.", "מָנוּ", "אָמְרוּ", "לוֹ.", "חֲכָמִים.", "שֶׁהֵן", "בְּשִׁיטַּת", "בֶּן", "עַזַּאי."]

abbrev baraita (atOnce : Bool) := atOnce
abbrev benAzzai (_atOnce : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 8).take 2 = ["לְרַב", "הוּנָא."]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 26).take 2 = ["לְרַב", "יְהוּדָה."]) else
  if p = «shimon-b-azzai» then decide ((words.drop 52).take 3 = ["בֶּן", "עַזַּאי", "אוֹמֵר."]) else
  if p = «rabbi-meir» then decide ((words.drop 63).take 3 = ["רִבִּי", "מֵאִיר", "אוֹמֵר."]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 40).take 5 = ["שֶׁלֹּא", "עָשָׂה", "מְלַאכְתָּן", "בְּבַת", "אַחַת."] ∧
     (words.drop 45).take 7 = ["הָא", "אִם", "עָשָׂה", "מְלַאכְתָּן", "בְּבַת", "אַחַת", "חַיָיב."]) ∧
    (baraita o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 55).take 6 = ["אֲפִילוּ", "עָשָׂה", "מְלַאכְתּוֹ", "בַת", "אַחַת", "פָּטוּר."]) ∧
    (baraita o ≠ benAzzai o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ThresholdCarrying
