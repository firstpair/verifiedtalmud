import VerifiedTalmud.Catalog
/-! 5:10:1. Keep the half-kav of legumes and half-log of oil fixed. When figs are available allow either a kav of dried figs or a maneh of fig cake. Otherwise allow equivalent other fruit. Budget fifty zuz each year for winter clothing, with the worn garments used in summer and retained by her. The next full cycle adds one annual provision. -/
namespace Talmud.AlternativeFoodsAndSeasonalClothing
open Catalog

def words : List String := ["משנה:", "נוֹתֵן", "לָהּ", "חֲצִי", "קַב", "קִיטְנִית", "וַחֲצִי", "לוֹג", "שֶׁמֶן.", "וְקַב", "גְּרוֹגְרוֹת", "אוֹ", "מָנֶה", "דְבֵילָה", "וְאִם", "אֵין", "לוֹ", "פּוֹסֵק", "לְעוּמָּתָן", "פֵּירוֹת", "מִמָּקוֹם", "אַחֵר.", "וְנוֹתְנִין", "לָהּ", "מִטָּה", "וּמַפֵּץ", "וְאִם", "אֵין", "לוֹ", "מִיטָּה", "מַפֵּץ", "מַחֲצֶלֶת.", "וְנוֹתְנִין", "לָהּ", "כִּפָּה", "לְרֹאשָׁהּ", "וַחֲגוֹר", "לְמָתְנֶיהָ", "וּמִנְעָל", "מִמּוֹעֵד", "לְמוֹעֵד.", "וְכֵלִים", "שֶׁלַּחֲמִשִּׁים", "זוּז", "מִשָּׁנָה", "לְשָּׁנָה.", "וְאֵין", "נוֹתְנִין", "לָהּ", "לֹא", "חֲדָשִׁים", "בִּימוֹת", "הַחַמָּה", "וְלֹא", "שְחָקִים", "בִּימוֹת", "הַגְּשָׁמִים.", "אֲבָל", "נוֹתְנִין", "לָהּ", "כֵּלִים", "שֶׁלַּחֲמִשִּׁים", "זוּז", "בִּימוֹת", "הַגְּשָׁמִים", "וְהִיא", "מִתְכַּסָּה", "בְּלָאוֹתֵיהֶן", "בִּימוֹת", "הַחַמָּה", "וְהַשְּׁחָקִין", "שֶׁלָּהּ."]

inductive Figs where
  | loose | pressed | equivalent
  deriving DecidableEq
def menu (f : Figs) (available : Bool) := (f == .equivalent) != available
def clothing (years : Nat) := 50 * years

theorem textualCase  :
    ((words.drop 3).take 6 = ["חֲצִי", "קַב", "קִיטְנִית", "וַחֲצִי", "לוֹג", "שֶׁמֶן."] ∧
     (words.drop 9).take 5 = ["וְקַב", "גְּרוֹגְרוֹת", "אוֹ", "מָנֶה", "דְבֵילָה"] ∧
     (words.drop 19).take 3 = ["פֵּירוֹת", "מִמָּקוֹם", "אַחֵר."]) ∧
    (menu .loose true = true ∧ menu .pressed true = true ∧ menu .equivalent false = true ∧ menu .equivalent true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Nat) :
    ((words.drop 41).take 5 = ["וְכֵלִים", "שֶׁלַּחֲמִשִּׁים", "זוּז", "מִשָּׁנָה", "לְשָּׁנָה."] ∧
     (words.drop 63).take 9 = ["בִּימוֹת", "הַגְּשָׁמִים", "וְהִיא", "מִתְכַּסָּה", "בְּלָאוֹתֵיהֶן", "בִּימוֹת", "הַחַמָּה", "וְהַשְּׁחָקִין", "שֶׁלָּהּ."]) ∧
    (clothing (y+1) = clothing y + 50) := by
  refine ⟨by decide, ?_⟩
  unfold clothing; omega

end Talmud.AlternativeFoodsAndSeasonalClothing
