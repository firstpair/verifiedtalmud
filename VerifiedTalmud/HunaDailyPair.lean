import VerifiedTalmud.Catalog
/-! 7:3:11. Rabbi Huna reports Rabbi Avin’s two daily offerings. A total one above any whole number of pairs cannot come from complete days. With the daily count in the camel account, one more pair determines the exact difference between two durations. -/
namespace Talmud.HunaDailyPair
open Catalog

def words : List String := ["רִבִּי", "חוּנָא", "בְשֵׁם", "רַב", "אָבִין", "קִנָּמוֹן", "מַאֲכָל", "עִזִּים", "הָיָה", "הָיוּ", "יִשְׂרָאֵל", "מְגַדְּלִין", "אוֹתוֹ.", "רִבִּי", "חוּנָא", "בְשֵׁם", "רִבִּי", "אָבִין", "שְׁנֵי", "תְמִידִין", "שֶׁהָיוּ", "מַקְרִיבִין", "בְּכָל", "יוֹם", "הָיוּ", "מַרְכִּיבִין", "אוֹתָן", "עַל", "גַּבֵּי", "גָּמָל", "וְרַגְלֵיהֶן", "נוֹגְעוֹת", "בָּאָרֶץ.", "רִבִּי", "חוּנָא", "בְשֵׁם", "רִבִּי", "אִידִי", "מַעֲשֶׂה", "בְּאֶחָד", "שֶׁקָּשַׁר", "עֵז", "לִתְאֵינָה", "וּבָא", "וּמָצָא", "דְבַשׁ", "וְחָלָב", "מְעוּרָבִין."]

def offerings (days : Nat) := 2 * days

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 0).take 2 = ["רִבִּי", "חוּנָא"]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 16).take 2 = ["רִבִּי", "אָבִין"]) else
  false

theorem textualCase (d n : Nat) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 13).take 11 = ["רִבִּי", "חוּנָא", "בְשֵׁם", "רִבִּי", "אָבִין", "שְׁנֵי", "תְמִידִין", "שֶׁהָיוּ", "מַקְרִיבִין", "בְּכָל", "יוֹם"]) ∧
    (offerings d ≠ 2 * n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold offerings
  omega

theorem consequence (d n : Nat) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 18).take 12 = ["שְׁנֵי", "תְמִידִין", "שֶׁהָיוּ", "מַקְרִיבִין", "בְּכָל", "יוֹם", "הָיוּ", "מַרְכִּיבִין", "אוֹתָן", "עַל", "גַּבֵּי", "גָּמָל"]) ∧
    (offerings d = offerings n + 2 ↔ d = n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold offerings
  omega

end Talmud.HunaDailyPair
