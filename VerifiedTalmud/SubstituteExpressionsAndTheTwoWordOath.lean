import VerifiedTalmud.Catalog
/-! 1:2:1. Compare the pointed forms in the three consecutive lists for offering, ban and nazirite status. Preserve the original spellings. Following the English grouping, take the last two words as one expression. The slices check the three lengths in order. -/
namespace Talmud.SubstituteExpressionsAndTheTwoWordOath
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "קוֹנָם", "קוֹנָח", "קוֹנָס", "הֲרֵי", "אֵילּוּ", "כִּנּוּיִין", "לְקָרְבָּן.", "חֵרֶק", "חֵרֶךְ", "חֶרֶף", "הֲרֵי", "אֵילּוּ", "כִּנּוּיִין", "לְחֵרֶם.", "נָזִיק", "נָזִיחַ", "פָּזִיחַ", "הֲרֵי", "אֵילּוּ", "כִּנּוּיִים", "לִנְזִירוּת.", "שְׁבוּתָה", "שְׁקוּקָה", "נָדַר", "בְּמוֹהִי", "הֲרֵי", "אֵילּוּ", "כִּנּוּיִים", "לִשְׁבוּעָה."]

abbrev forms1131 (start : Nat) := (words.drop start).take 3
abbrev first1131 := forms1131 2
abbrev second1131 := forms1131 9
abbrev third1131 := forms1131 16
abbrev oath1131 := (words.drop 23).take 4

theorem textualCase  :
    ((words.drop 2).take 7 = ["קוֹנָם", "קוֹנָח", "קוֹנָס", "הֲרֵי", "אֵילּוּ", "כִּנּוּיִין", "לְקָרְבָּן."] ∧
     (words.drop 9).take 7 = ["חֵרֶק", "חֵרֶךְ", "חֶרֶף", "הֲרֵי", "אֵילּוּ", "כִּנּוּיִין", "לְחֵרֶם."] ∧
     (words.drop 16).take 7 = ["נָזִיק", "נָזִיחַ", "פָּזִיחַ", "הֲרֵי", "אֵילּוּ", "כִּנּוּיִים", "לִנְזִירוּת."]) ∧
    ((first1131 ++ second1131 ++ third1131).length = 9 ∧ (first1131 ++ second1131 ++ third1131).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 8 = ["שְׁבוּתָה", "שְׁקוּקָה", "נָדַר", "בְּמוֹהִי", "הֲרֵי", "אֵילּוּ", "כִּנּוּיִים", "לִשְׁבוּעָה."]) ∧
    ([(oath1131.take 1).length, ((oath1131.drop 1).take 1).length, (oath1131.drop 2).length] = [1,1,2]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SubstituteExpressionsAndTheTwoWordOath
