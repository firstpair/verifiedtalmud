import VerifiedTalmud.Catalog
/-! 10:1:13. The first flag marks that he gave charity, the second that he asks for its reward at once; only the two together describe the man of the verse, whom Rebbi Simon likens to one who hands over sack, coin and measure and says “fill it”. The first flag marks good deeds done, the second that their reward was collected in this world; merit is left for the children only when it was not collected, which is why Moses could say “I shall remember My covenant with Jacob”. -/
namespace Talmud.ImmediateRewardForfeitsMerit
open Catalog

def words : List String := ["דָּבָר", "אַחֵר.", "יָד", "לְיָד", "לֹא", "יִנָּקֶה", "רָּע.", "אָמַר", "רִבִּי", "פִינְחָס.", "זֶה", "שֶׁהוּא", "עוֹשֶׂה", "צְדָקָה", "וּמְבַקֵּשׁ", "לִיטּוֹל", "שְׂכָרָהּ", "מִיָּד.", "אָמַר", "רִבִּי", "סִימוֹן.", "כְּאִינַּשׁ", "דַּאֲמַר.", "הָא", "שַׂקָּא", "וָהָא", "סִלְעָא", "וְהָא", "סְאָתָא.", "קוּם", "כּוּל.", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן.", "שֶׁהֲרֵי", "אָבוֹת", "הָעוֹלָם", "אִילּוּ", "בִיקְשׁוּ", "לִיטּוֹל", "שְׂכַר", "מִצְוֹת", "שֶׁעָשׂוּ", "בָּעוֹלָם", "הַזֶּה", "מֵאֵיכָן", "הָיְתָה", "הַזְּכוּת", "קַיֶימֶת", "לִבְנֵיהֶם", "אַחֲרֵיהֶם.", "הוּא", "שֶׁמֹּשֶׁה", "אָמַר", "לְיִשְׂרָאֵל", "וְזָכַרְתִּי", "אֶת", "בְּרִיתִי", "יַעֲקֹב", "וגו׳."]

abbrev handToHand (gaveCharity wantsRewardNow : Bool) := gaveCharity && wantsRewardNow
abbrev meritLeftForChildren (didGood tookRewardHere : Bool) := didGood && !tookRewardHere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 7).take 3 = ["אָמַר", "רִבִּי", "פִינְחָס."]) else
  if p = «rabbi-simon» then decide ((words.drop 18).take 3 = ["אָמַר", "רִבִּי", "סִימוֹן."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-simon» = true ∧
     (words.drop 10).take 7 = ["זֶה", "שֶׁהוּא", "עוֹשֶׂה", "צְדָקָה", "וּמְבַקֵּשׁ", "לִיטּוֹל", "שְׂכָרָהּ"]) ∧
    (handToHand true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-simon» = true ∧
     (words.drop 46).take 5 = ["מֵאֵיכָן", "הָיְתָה", "הַזְּכוּת", "קַיֶימֶת", "לִבְנֵיהֶם"]) ∧
    (meritLeftForChildren true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ImmediateRewardForfeitsMerit
