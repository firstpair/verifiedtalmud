import VerifiedTalmud.Catalog
/-! 1:1:14. Comparing word sequences by Hebrew letters, search for the Judean opening and the five-word Galilean refrain. Each occurs exactly four times, despite differences in the length of the examples. Check all four pairs in sequence. The combined list alternates in strictly increasing textual order. The final five-word refrain ends immediately before the general rule. -/
namespace Talmud.YehudahAndFourContrastsWithGalilee
open Catalog

def words : List String := ["תַּנֵּי.", "אָמַר", "רִבִּי", "יוּדָה.", "בִּיהוּדָה", "בָרִאשׁוֹנָה", "הָיוּ", "מַעֲמִידִין", "אוֹתָן", "שְׁנֵי", "שׁוּשְׁבִּינִין.", "אֶחָד", "מִשֶּׁל", "כַּלָּה", "וְאֶחָד", "מִשֶּׁלְּחָתָן.", "אַף", "עַל", "פִּי", "כֵן", "לֹא", "הָיוּ", "מַעֲמִידִין", "אוֹתָן", "אֶלָּא", "בִשְׁעַת", "נִישּׂוּאִין.", "וּבְגָלִיל", "לֹא", "הָיוּ", "עוֹשִׂין", "כֵּן.", "בִּיהוּדָה", "בָרִאשׁוֹנָה", "הָיוּ", "מְיַיחֲדִין", "הֶחָתָן", "אֶצֶל", "הַכַּלָּה", "שָׁעָה", "כְדֵי", "שֶׁיְּהֵא", "לִבּוֹ", "גַס", "בָּהּ.", "וּבְגָלִיל", "לֹא", "הָיוּ", "עוֹשִׂין", "כֵּן.", "בִּיהוּדָה", "בָרִאשׁוֹנָה", "הָיוּ", "הַשּׁוּשְׁבִּינִין", "מְפַשְׁפְּשִׁין", "בִּמְקוֹם", "הֶחָתָן", "וּבִמְקוֹם", "הַכַּלָּה.", "וּבְגָלִיל", "לֹא", "הָיוּ", "עוֹשִׂין", "כֵּן.", "בִּיהוּדָה", "בָרִאשׁוֹנָה", "הָיוּ", "הַשּׁוּשְׁבִּינִין", "יְשֵׁינִין", "בִּמְקוֹם", "חָתָן", "וּבִמְקוֹם", "כַּלָּה.", "וּבְגָלִיל", "לֹא", "הָיוּ", "עוֹשִׂין", "כֵּן.", "כָּל", "שֶׁלֹּא", "נָהַג", "כְּמִנְהַג", "זֶה", "אֵינוֹ", "יָכוֹל", "לִטְעוֹן", "טַעֲנַת", "בְּתוּלִים."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def scan (i n : Nat) := (List.range words.length).filter fun j => ((words.drop j).take n).map letters == ((words.drop i).take n).map letters
def openings := scan 4 2
def endings := scan 27 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רִבִּי", "יוּדָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["בִּיהוּדָה", "בָרִאשׁוֹנָה", "הָיוּ", "מַעֲמִידִין"] ∧
     (words.drop 27).take 5 = ["וּבְגָלִיל", "לֹא", "הָיוּ", "עוֹשִׂין", "כֵּן."] ∧
     (words.drop 32).take 4 = ["בִּיהוּדָה", "בָרִאשׁוֹנָה", "הָיוּ", "מְיַיחֲדִין"] ∧
     (words.drop 50).take 5 = ["בִּיהוּדָה", "בָרִאשׁוֹנָה", "הָיוּ", "הַשּׁוּשְׁבִּינִין", "מְפַשְׁפְּשִׁין"] ∧
     (words.drop 64).take 5 = ["בִּיהוּדָה", "בָרִאשׁוֹנָה", "הָיוּ", "הַשּׁוּשְׁבִּינִין", "יְשֵׁינִין"]) ∧
    (openings.length = 4 ∧ endings.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 5 = ["אֶחָד", "מִשֶּׁל", "כַּלָּה", "וְאֶחָד", "מִשֶּׁלְּחָתָן."] ∧
     (words.drop 27).take 5 = ["וּבְגָלִיל", "לֹא", "הָיוּ", "עוֹשִׂין", "כֵּן."] ∧
     (words.drop 78).take 5 = ["כָּל", "שֶׁלֹּא", "נָהַג", "כְּמִנְהַג", "זֶה"]) ∧
    (((openings.zip endings).flatMap fun p => [p.1,p.2]).Pairwise (· < ·) ∧ endings.getLast? = some (78-5)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudahAndFourContrastsWithGalilee
