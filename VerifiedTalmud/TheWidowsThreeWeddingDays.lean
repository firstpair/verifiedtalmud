import VerifiedTalmud.Catalog
/-! 1:1:11. Number the days of the week from one. The only three-day run whose last day is the seventh starts on the fifth. A return the following morning would coincide with the first of the two further days in the described sequence. The two remaining days are exactly Friday and the Sabbath. -/
namespace Talmud.TheWidowsThreeWeddingDays
open Catalog

def words : List String := ["וְאַלְמָנָה", "בַּיּוֹם", "הַחֲמִישִׁי.", "שֶׁאִם", "אוֹמֵר", "אַתְּ", "לוֹ", "בְּאֶחָד", "מִכָּל", "יְמוֹת", "הַשָּׁנָה", "אַף", "הוּא", "מַשְׁכִּים", "וְיוֹצֵא", "לִמְלַאכְתּוֹ.", "מִתּוֹךְ", "שֶׁאַתְּ", "אוֹמֵר", "לוֹ", "בַחֲמִישִׁי", "בְשַׁבָּת", "אַף", "הוּא", "שָׂמֵחַ", "עִמָּהּ", "חֲמִישִי", "שִׁישִׁי", "וּשְׁבִיעִי."]

def spanDays (start : Nat) := (List.range 3).map fun i => start+i

theorem textualCase (d : Nat) :
    ((words.drop 0).take 3 = ["וְאַלְמָנָה", "בַּיּוֹם", "הַחֲמִישִׁי."] ∧
     (words.drop 26).take 3 = ["חֲמִישִי", "שִׁישִׁי", "וּשְׁבִיעִי."]) ∧
    ((spanDays d).getLast? = some 7 ↔ d = 5) := by
  refine ⟨by decide, ?_⟩
  change some (d+2) = some 7 ↔ _; simp

theorem consequence  :
    ((words.drop 11).take 5 = ["אַף", "הוּא", "מַשְׁכִּים", "וְיוֹצֵא", "לִמְלַאכְתּוֹ."] ∧
     (words.drop 22).take 7 = ["אַף", "הוּא", "שָׂמֵחַ", "עִמָּהּ", "חֲמִישִי", "שִׁישִׁי", "וּשְׁבִיעִי."]) ∧
    ((spanDays 5).drop 1 = [6,7] ∧ ((spanDays 5).filter (· < 6)) = [5]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWidowsThreeWeddingDays
