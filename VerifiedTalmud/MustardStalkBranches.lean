import VerifiedTalmud.Catalog
/-! 7:3:15. Count the three branches and the one that split off. The story reports three kav from the one branch. Equal yields for all three branches are a hypothetical, not a claim of the text. -/
namespace Talmud.MustardStalkBranches
open Catalog

def words : List String := ["חַד", "בַּר", "נַשׁ", "הֲוָה", "זְרַע", "חַקְלָא", "לֶפֶת", "וַהֲוָה", "מְקַטֵּעַ", "וּמַזְבִּין.", "מַעֲשֶׂה", "בְשׁוּעָל", "שֶׁבָּא", "וְקִינֵּן", "בְּרֹאשָׁהּ", "שֶׁל", "לֶפֶת.", "מַעֲשֶׂה", "בְשִׁיחִין", "בְּקֶלַח", "אֶחָד", "שֶׁל", "חַרְדָּל", "שֶׁהָיוֹ", "בוֹ", "שְׁלֹשָׁה", "בַדִּין", "וְנִפְשַׁח", "אֶחָד", "מֵהֶן", "וְסִיכְּכוּ", "סוּכַּת", "הַיּוֹצְרִין", "וּמָצְאוּ", "בוֹ", "שְׁלֹשֶׁת", "קַבִּין", "שֶׁל", "חַרְדָּל.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא", "קֶלַח", "אֶחָד", "שֶׁל", "חַרְדָּל", "הָיָה", "לִי", "בְּתוֹךְ", "שֶׁלִּי", "וְהָיִיתִי", "עוֹלֶה", "בוֹ", "כְּעוֹלֵה", "בְרֹאשׁ", "הַתְּאֵנָה."]

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-chalafta» then decide ((words.drop 41).take 3 = ["שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא"]) else
  false

theorem textualCase (b broke : Nat) :
    (inPassage «shimon-b-chalafta» = true ∧
     (words.drop 23).take 7 = ["שֶׁהָיוֹ", "בוֹ", "שְׁלֹשָׁה", "בַדִּין", "וְנִפְשַׁח", "אֶחָד", "מֵהֶן"]) ∧
    (b = 3 → broke = 1 → b - broke = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (per total : Nat) :
    (inPassage «shimon-b-chalafta» = true ∧
     (words.drop 33).take 5 = ["וּמָצְאוּ", "בוֹ", "שְׁלֹשֶׁת", "קַבִּין", "שֶׁל"]) ∧
    (per = 3 → total = 3 * per → total = 9) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MustardStalkBranches
