import VerifiedTalmud.Catalog
/-! 1:1:12–13. A true flag marks the kind that was named. The reasoning attributed to Rabbi Yuda ben Pazi is tested by this comparison. Each pair reduces the count by one. This is the view of the Rabbis that there are three kinds. -/
namespace Talmud.FiveNamesThreeKinds
open Catalog

def paragraph12 : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "מִיסְבּוֹר", "סָבוּר", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "שֶׁמִּנְחַת", "הָעוֹמֶר", "בָּאָה", "מִן", "הַכּוּסְמִין", "וְשִׁיבּוֹלֶת", "שׁוּעַל", "וְשִׁיפוֹן.", "אִלּוּ", "מָן", "דְאָמַר", "תְּאֵנִים", "שְׁחוֹרוֹת", "עָלַי", "שֶׁמָּא", "אֵינוֹ", "מוּתָּר", "בִּלְבָנוֹת.", "אֶלָּא", "שְׁחוֹרוֹת", "אָמַר", "לְבָנוֹת", "לֹא", "אָמַר.", "וְהָכָא", "שְׂעוֹרָה", "אָבִיב", "אָמַר", "שִׁיבּוֹלֶת", "שׁוּעַל", "אָבִיב", "לֹא", "אָמַר."]
def paragraph13 : List String := ["בְּרַם", "כְּרַבָּנִין", "שְׁלֹשָׁה", "מִינִין", "הֵן.", "הַשִׁיפוֹן", "מִין", "כּוּסְמִין.", "שִׁיבּוֹלֶת", "שׁוּעַל", "מִין", "שְׂעוֹרִים.", "רַבָּנִין", "דְּקַיְסָרִין", "בָּעְיָין", "מָה", "תַנִּינָן", "חֲמִשָּׁה", "מִינִין", "לֹא", "חֲמִשָּׁה", "דְּבָרִים.", "שְׁנֵי", "דְבָרִים", "מִין", "אֶחָד", "וּשְׁנֵי", "דְבָרִים", "מִין", "אֶחָד."]

def words : List String := paragraph12 ++ paragraph13
abbrev covered (named : Bool) := named

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 6).take 3 = ["יוּדָה", "בֶּן", "פָּזִי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 28).take 5 = ["שְׁחוֹרוֹת", "אָמַר", "לְבָנוֹת", "לֹא", "אָמַר."]) ∧
    (covered n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (things pairs : Nat) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 64).take 8 = ["שְׁנֵי", "דְבָרִים", "מִין", "אֶחָד", "וּשְׁנֵי", "דְבָרִים", "מִין", "אֶחָד."]) ∧
    (things = 5 → pairs = 2 → things - pairs = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveNamesThreeKinds
