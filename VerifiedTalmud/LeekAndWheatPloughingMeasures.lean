import VerifiedTalmud.Catalog
/-! 7:2:19. Use a common unit of area. Mattaniah requires room for a leek, Aḥa bar Rav for a wheat sprout. Leave the relative sizes open. Test the two names and their assigned crops, then evaluate each threshold at the other’s minimum. -/
namespace Talmud.LeekAndWheatPloughingMeasures
open Catalog

def words : List String := ["כָּל", "אֲבוֹת", "מְלָאכוֹת", "מִן", "הַמִּשְׁכָּן", "לָמְדוּ.", "מַה", "חֲרִישָׁה", "הָיְתָה", "בַמִּשְׁכָּן.", "שֶׁהָיוּ", "חוֹרְשִׁין", "לִיטַּע", "סַמְמָנִין.", "כַּמָּה", "יַחֲרוּשׁ", "וִיהֵא", "חַיָיב.", "רִבִּי", "מַתַּנְיָה", "אָמַר.", "כְּדֵי", "לִיטַּע", "כְּרֵישָׂה.", "רִבִּי", "אָחָה", "בַּר", "רַב.", "כְּדֵי", "לִיטַּע", "זִכְרוּתָהּ", "שֶׁל", "חִיטָּה.", "תַּמָּן", "תַּנִּינָן.", "זֶרַע", "קִישּׁוּאִין", "שְׁנַיִם", "חַיָיב.", "זֶרַע", "דְּילוּעִים", "שְׁנַיִם.", "זֶרַע", "פּוֹל", "מִצְרִי", "שְׁנַיִם.", "תַּנֵּי.", "חִטִּים", "מָדִיּוֹת", "שְׁתַּיִם.", "רִבִּי", "שְׁמוּאֵל", "בְשֵׁם", "רִבִּי", "זְעִירָא.", "חִיטִּין", "עַל", "יְדֵי", "שֶׁהֵן", "חֲבִיבוֹת", "עָשׁוּ", "אוֹתָן", "כִּשְׁאַר", "זֵירְעוֹנֵי", "גִינָּה", "שֶׁאֵינָן", "נֶאֱכָלִין.", "וְכָל", "דָּבָר", "שֶׁהוֹא", "לַהֲנָיַית", "קַרְקַע", "חַיָיב", "מִשּׁוּם", "חוֹרֵשׁ.", "הַחוֹפֵר.", "הָחוֹרֵץ.", "הָנּוֹעֵץ.", "הָמְדַיֵיר.", "הַמְעַדֵּר.", "הַמְזַבֵּל.", "הַמְכַבֵּד.", "הַמְרַבֵּץ.", "הַמְפַעְפֵּעַ", "גּוּשִׁים.", "הַמַּבְרֶה", "בַּחֳרַשִׁים.", "הַמַּצִית", "אֶת", "הָאוּר", "בְּחִישַׁת", "קָנִים", "וּבְאֲגַם", "תְּמָרִים.", "וּכְרִבִּי", "זְעִירָא", "אַמָּת", "הַמַּיִם", "שֶׁהִיא", "מַכְשֶׁרֶת", "צְדָדֵיהָ", "לִזְרִיעָה.", "הַמְסַקֵּל.", "הַבּוֹנֶה", "מַדְרֵיגוּת.", "הַמְמַלֵּא", "אֶת", "הַנְּקָעִים", "שֶׁתַּחַת", "הַזְּתִים.", "וְהָעוֹשֶׂה", "עוּגִּיּוֹת", "לַגְפָנִים.", "וְכָל", "דָּבָר", "שֶׁהוֹא", "לַהֲנָיַית", "קַרְקַע", "חַיָיב", "מִשּׁוּם", "חוֹרֵשׁ."]

abbrev plough1220 (area need : Nat) := need ≤ area
abbrev units1220 := [(«rebbi-mattaniah»,"leek"),(«rebbi-aha-b-rav»,"wheat sprout")]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-mattaniah» then decide ((words.drop 18).take 2 = ["רִבִּי", "מַתַּנְיָה"]) else
  if p = «rebbi-aha-b-rav» then decide ((words.drop 24).take 4 = ["רִבִּי", "אָחָה", "בַּר", "רַב."]) else
  false

theorem textualCase (a leek wheat : Nat) :
    (inPassage «rebbi-mattaniah» = true ∧
     inPassage «rebbi-aha-b-rav» = true ∧
     (words.drop 14).take 19 = ["כַּמָּה", "יַחֲרוּשׁ", "וִיהֵא", "חַיָיב.", "רִבִּי", "מַתַּנְיָה", "אָמַר.", "כְּדֵי", "לִיטַּע", "כְּרֵישָׂה.", "רִבִּי", "אָחָה", "בַּר", "רַב.", "כְּדֵי", "לִיטַּע", "זִכְרוּתָהּ", "שֶׁל", "חִיטָּה."]) ∧
    ((plough1220 a leek ∧ ¬ plough1220 a wheat) ↔ leek ≤ a ∧ a < wheat) := by
  refine ⟨by decide, ?_⟩
  unfold plough1220
  omega

theorem consequence (l w : Nat) :
    (inPassage «rebbi-mattaniah» = true ∧
     inPassage «rebbi-aha-b-rav» = true ∧
     (words.drop 21).take 3 = ["כְּדֵי", "לִיטַּע", "כְּרֵישָׂה."] ∧
     (words.drop 28).take 5 = ["כְּדֵי", "לִיטַּע", "זִכְרוּתָהּ", "שֶׁל", "חִיטָּה."]) ∧
    (units1220.head? = some («rebbi-mattaniah»,"leek") ∧ units1220[1]? = some («rebbi-aha-b-rav»,"wheat sprout") ∧ ((∀ a, plough1220 a l ↔ plough1220 a w) ↔ l = w)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  constructor
  · intro h
    exact Nat.le_antisymm ((h w).mpr (Nat.le_refl w)) ((h l).mp (Nat.le_refl l))
  · intro h
    subst w
    intro a
    exact Iff.rfl

end Talmud.LeekAndWheatPloughingMeasures
