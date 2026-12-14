import VerifiedTalmud.Catalog
/-! 9:1:4. One each for the Euphrates, the statue of Mercury, Nebuchadnezzar’s house, the furnace and lions’ den, and the place dust is taken from. Sight 3 is his house; sight 6 is Babylon itself, for which a verse of destruction is said rather than a sixth benediction. -/
namespace Talmud.FiveBenedictionsOnSeeingBabylon
open Catalog

def words : List String := ["הָרוֹאֶה", "בָּבֶל", "צָרִיךְ", "לְבָרֵךְ", "חָמֵשׁ", "בְּרָכוֹת.", "רֹאֶה", "פְרָת", "אוֹמֵר", "בָּרוּךְ", "עוֹשֶׂה", "בְּרֵאשִׁית.", "רֹאֶה", "מֶרְקוּלִיס", "אוֹמֵר", "בָּרוּךְ", "אֶרֶךְ", "אַפַּיִם.", "רֹאֶה", "בֵיתוֹ", "שֶׁל", "נְבוּכַדְנֶצַּר", "אוֹמֵר", "בָּרוּךְ", "שֶׁהֶחֱרִיב", "בֵּיתוֹ", "שֶׁל", "אוֹתוֹ", "רָשָׁע.", "רֹאֶה", "מְקוֹם", "כִּבְשָׁן", "הָאֵשׁ", "וְגוֹב", "אֲרָיוֹת", "אוֹמֵר", "בָּרוּךְ", "שֶׁעָשָׂה", "נִיסִּים", "לַאֲבֹתֵינוּ", "בַּמָּקוֹם", "הַזֶּה.", "רֹאֶה", "מָקוֹם", "שֶׁנּוֹטְלִין", "מִמֶּנּוּ", "עָפָר", "אוֹמֵר", "בָּרוּךְ", "אוֹמֵר", "וְעוֹשֶׂה", "בָּרוּךְ", "גּוֹזֵר", "וּמְקַיֵים.", "רֹאֶה", "בָּבֶל", "אוֹמֵר", "וְטֵאטֵאתִיהָ", "בְּמַטְאֲטֵא", "הַשְׁמֵד."]

abbrev benediction (inBabylon : Bool) (sight : Nat) := inBabylon && decide (1 ≤ sight ∧ sight ≤ 5)

def inPassage (p : Person) : Bool :=
  if p = «nebuchadnezzar» then decide ((words.drop 21).take 1 = ["נְבוּכַדְנֶצַּר"]) else
  false

theorem textualCase (e m h f d : Nat) :
    (inPassage «nebuchadnezzar» = true ∧
     (words.drop 0).take 6 = ["הָרוֹאֶה", "בָּבֶל", "צָרִיךְ", "לְבָרֵךְ", "חָמֵשׁ", "בְּרָכוֹת."]) ∧
    (e = 1 → m = 1 → h = 1 → f = 1 → d = 1 → e + m + h + f + d = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «nebuchadnezzar» = true ∧
     (words.drop 18).take 8 = ["רֹאֶה", "בֵיתוֹ", "שֶׁל", "נְבוּכַדְנֶצַּר", "אוֹמֵר", "בָּרוּךְ", "שֶׁהֶחֱרִיב", "בֵּיתוֹ"]) ∧
    (benediction true 3 = true ∧ benediction true 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveBenedictionsOnSeeingBabylon
