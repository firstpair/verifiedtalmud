import VerifiedTalmud.Catalog
/-! 7:2:18. Count the actions between the attribution and the word for derivatives in the horn and plowing clauses. The primary acts precede each list. Classify the actual Hebrew words by membership. Each of the first three belongs only to the horn list and each of the last three only to plowing. -/
namespace Talmud.HiyyasTwoListsOfDerivatives
open Catalog

def words : List String := ["כָּל", "הֵן", "דְּתַנִּינָן", "אָבוֹת", "יֵשׁ", "לָהֶן", "תּוֹלְדוֹת.", "תַּמָּן", "תַּנִּינָן.", "אַרְבַּע", "אֲבוֹת", "נְזִיקִין.", "הַשּׁוֹר.", "זֶה", "הַקֶּרֶן.", "נְגִיחָה", "וּדְחִיפָה", "אָב.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "נָשַׁךְ", "רָבַץ", "בָּעַט", "תּוֹלְדוֹת", "לַקֶּרֶן.", "תַּמָּן", "תַּנִּינָן.", "אֲבוֹת", "הַטּוּמְאָה", "הַשֶּׁרֶץ", "וְשִׁכְבַת", "זֶרַע.", "תּוֹלָדוֹת", "הַשֶּׁרֶץ", "אֵי", "זֶהוּ.", "רִבִּי", "יוּדָה", "בְשֵׁם", "רִבִּי", "נָחוּם.", "מַדָּפוֹת.", "מָהוּ", "מַדָּפוֹת.", "מַגָּעוֹת.", "אַב", "הַטּוּמְאָה", "מְטַמֵּא", "אֶת", "הַכֹּל.", "וְולַד", "הַטּוּמְאָה", "אֵינוֹ", "מְטַמֵּא", "אֶלָּא", "אוֹכְלִין", "וּמַשְׁקִין", "וּכְלֵי", "חֶרֶשׂ.", "אוֹכְלִין", "וּמַשְׁקִין", "וּכְלֵי", "אֵינָן", "נַעֲשִׂין", "אַב", "הַטּוּמְאָה", "לְטַמֵּא.", "זִיבָה.", "וְהָכָא", "תַנִּינָן.", "אֲבוֹת", "מְלָאכוֹת", "אַרְבָּעִים", "חָסֵר", "אַחַת.", "חֲרִישָׁה", "אָב.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "חָפַר", "חָרַץ", "נָעַץ", "תּוֹלְדוֹת", "לַחֲרִישָׁה."]

abbrev hornActs := (words.drop 21).take 3
abbrev plowingActs := (words.drop 81).take 3
abbrev derivativeOf104 (w : String) := (hornActs.contains w, plowingActs.contains w)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 19).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 3 = ["נְגִיחָה", "וּדְחִיפָה", "אָב."] ∧
     (words.drop 18).take 8 = ["תַּנֵּי", "רִבִּי", "חִיָיה.", "נָשַׁךְ", "רָבַץ", "בָּעַט", "תּוֹלְדוֹת", "לַקֶּרֶן."] ∧
     (words.drop 76).take 2 = ["חֲרִישָׁה", "אָב."] ∧
     (words.drop 78).take 8 = ["תַּנֵּי", "רִבִּי", "חִיָיה.", "חָפַר", "חָרַץ", "נָעַץ", "תּוֹלְדוֹת", "לַחֲרִישָׁה."]) ∧
    (hornActs.length = 3 ∧ plowingActs.length = hornActs.length ∧ (hornActs ++ plowingActs).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 21).take 5 = ["נָשַׁךְ", "רָבַץ", "בָּעַט", "תּוֹלְדוֹת", "לַקֶּרֶן."] ∧
     (words.drop 81).take 5 = ["חָפַר", "חָרַץ", "נָעַץ", "תּוֹלְדוֹת", "לַחֲרִישָׁה."]) ∧
    ((hornActs ++ plowingActs).map derivativeOf104 = List.replicate 3 (true, false) ++ List.replicate 3 (false, true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HiyyasTwoListsOfDerivatives
