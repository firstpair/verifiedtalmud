import VerifiedTalmud.Catalog
/-! 1:1:11–12. Phase 0 is day, 1 dusk, 2 night: red is day, silver is dusk, and black is night. Rebbi places dusk when the sun’s disk begins to set as the moon rises; Rebbi Ḥanina when it has finished setting. The model gives a moment when the sun has started but not finished setting. -/
namespace Talmud.RedSilverAndBlackSky
open Catalog

def paragraph11 : List String := ["תַּנִּי", "כָּל", "זְמָן", "שֶׁפְּנֵי", "מִזְרַח", "מַאֲדִימוֹת", "זֶהוּ", "יוֹם.", "הִכְסִיפוּ", "זֶהוּ", "בֵין", "הַשְּׁמָשוֹת.", "הִשְׁחִירוּ", "נַעֲשֶׂה", "הָעֶלְיוֹן", "שָׁוֶה", "לַתַּחְתּוֹן", "זֶהוּ", "לַיְלָה."]
def paragraph12 : List String := ["רִבִּי", "אוֹמֵר", "הַלְּבָנָה", "בִתְקוּפָתָהּ", "הִתְחִיל", "גַּלְגַּל", "חַמָּה", "לְשַׁקֵּעַ", "וּתְחִילַּת", "גַּלְגַּל", "לְבָנָה", "לַעֲלוֹת", "זֶהוּ", "בֵין", "הַשְּׁמָשׁוֹת.", "אָמַר", "רִבִּי", "חֲנִינָא", "סוֹף", "גַּלְגַּל", "חַמָּה", "לְשַׁקֵּעַ", "וּתְחִילַּת", "גַּלְגַּל", "לְבָנָה", "לַעֲלוֹת.", "וְתַנִּי", "שְׁמוּאֵל", "כֵּן", "אֵין", "הַלְּבָנָה", "זוֹרַחַת", "בְּשָׁעָה", "שֶׁהָחַמָּה", "שׁוֹקַעַת", "וְלֹא", "שׁוֹקַעַת", "בְּשָׁעָה", "שֶׁהָחַמָּה", "זוֹרַחַת."]

def words : List String := paragraph11 ++ paragraph12
abbrev phase (red silver : Bool) : Nat := if red then 0 else if silver then 1 else 2
abbrev duskByRebbi (sunStartedSetting sunFinishedSetting moonRising : Bool) := sunStartedSetting && moonRising
abbrev duskByHanina (sunStartedSetting sunFinishedSetting moonRising : Bool) := sunFinishedSetting && moonRising

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 19).take 1 = ["רִבִּי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 36).take 1 = ["חֲנִינָא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 46).take 1 = ["שְׁמוּאֵל"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 3 = ["הִכְסִיפוּ", "זֶהוּ", "בֵין"]) ∧
    (phase true false = 0 ∧ phase false true = 1 ∧ phase false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 7 = ["אָמַר", "רִבִּי", "חֲנִינָא", "סוֹף", "גַּלְגַּל", "חַמָּה", "לְשַׁקֵּעַ"]) ∧
    (duskByRebbi true false true = true ∧ duskByHanina true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedSilverAndBlackSky
