import VerifiedTalmud.Catalog
/-! 2:1:5. Measure in forty-eighths of a kav. For a bet seah the two reference amounts are 48 and 24 such units. Combine the inedible garden seeds before comparing. Compare the two sowing rates at the same resolution. The discussion appeals to appearance even for the twenty-fourth part of half a kav. -/
namespace Talmud.SmallGardenSeedThreshold
open Catalog

def words : List String := ["אֶלָּא", "בְּשֶׁנִּתְעָרְבוּ", "דֶּרֶךְ", "מַכְנֵס.", "וְהָא", "תַנִּינָן", "בֶּאֱמֶת", "אָמְרוּ", "זֵירְעוֹנֵי", "גִינָּה", "שֶׁאֵינָן", "נֶאֱכָלִין", "מִצְטָרְפִין", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה.", "בְּנוֹפֵל", "לְבֵית", "סְאָה.", "וְתַנֵּי", "עֲלָהּ", "בְּגִין", "קַב", "וַחֲצִי", "קַב.", "וְאֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה", "לַחֲצִי", "קַב", "טָב", "הוּא", "כְּלוּם.", "עַד", "כָּאן", "חָשׁוּ", "לְמַרְאִית", "הָעַיִן.", "מִיכַּן", "וְאֵילַךְ", "לֹא", "חָשׁוּ", "לְמַרְאִית", "הָעַיִן."]

abbrev visible1792 (seed norm : Nat) := 24 * seed ≥ norm

theorem textualCase (a b : Nat) :
    ((words.drop 8).take 8 = ["זֵירְעוֹנֵי", "גִינָּה", "שֶׁאֵינָן", "נֶאֱכָלִין", "מִצְטָרְפִין", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה."] ∧
     (words.drop 19).take 6 = ["וְתַנֵּי", "עֲלָהּ", "בְּגִין", "קַב", "וַחֲצִי", "קַב."]) ∧
    ((visible1792 (a+b) 48 ↔ 2 ≤ a+b) ∧ (visible1792 (a+b) 24 ↔ 1 ≤ a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold visible1792 <;> omega

theorem consequence (n : Nat) :
    ((words.drop 25).take 8 = ["וְאֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה", "לַחֲצִי", "קַב", "טָב", "הוּא", "כְּלוּם."] ∧
     (words.drop 33).take 11 = ["עַד", "כָּאן", "חָשׁוּ", "לְמַרְאִית", "הָעַיִן.", "מִיכַּן", "וְאֵילַךְ", "לֹא", "חָשׁוּ", "לְמַרְאִית", "הָעַיִן."]) ∧
    (visible1792 n 24 ∧ ¬ visible1792 n 48 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold visible1792 <;> omega

end Talmud.SmallGardenSeedThreshold
