import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:2:31. Simeon was defiled by the king’s spittle and his brother Jehudah served in his place, so their mother saw two sons as High Priests that day. Qimḥit had seven sons and all seven served. -/
namespace Talmud.KimhitsSonsInOneDay
open Catalog

def words : List String := ["מַעֲשֶׂה", "בְשִׁמְעוֹן", "בֶּן", "קִמְחִית", "שֶׁיָּצָא", "לְטַיֵיל", "עִם", "הַמֶּלֶךְ", "עֶרֶב", "יוֹם", "הַכִּיפּוּרִים", "עִם", "חֲשֵׁיכָה.", "וְנִתְּזָה", "צִינּוֹרָה", "שֶׁלְּרוֹק", "מִפִּיו", "עַל", "בְּגָדָיו", "וְטִימְּאַתּוּ.", "וְנִכְנַס", "יְהוּדָה", "אָחִיו", "וְשִׁימֵּשׁ", "תַּחְתָּיו.", "אוֹתוֹ", "הַיּוֹם", "רָאָת", "אִימָּן", "שְׁנֵי", "בָנֶיהָ", "כֹּהֲנִים", "גְּדוֹלִים.", "שִׁבְעָה", "בָנִים", "הָיוּ", "לָהּ", "לְקִמְחִית", "וְכוּלָּן", "שִׁימְּשׁוּ", "בִכְהוּנָּה", "גְדוֹלָה.", "שָׁלְחוּ", "וְאָמְרוּ", "לְקִמְחִית.", "מַה", "מַעֲשִׂים", "טוֹבִים", "יֵשׁ", "בְּיָדֵךְ.", "אָמְרָה", "לָהֶן.", "יָבוֹא", "עָלַי", "אִם", "רָאוּ", "קוֹרוֹת", "בֵּיתִי", "שְׂעָרוֹת", "רֹאשִׁי", "וְאִימְרַת", "חָלּוּקִי", "מִיָּמַיי.", "אָמְרִין.", "כָּל", "קִמְחַיָיא", "קִימְחִין", "וְקִימְחָא", "דְקִימְחִית", "סוֹלֶת.", "קָרְאוּ", "עָלֶיהָ", "הַפָּסוּק", "הַזֶּה", "כָּל", "כְּבוּדָּה", "בַת", "מֶלֶךְ", "פְּנִימָה", "מִמִּשְׁבְּצוֹת", "זָהָב", "לְבוּשָׁהּ."]

abbrev highPriestsThatDay (officiant substitute : Nat) : Nat := officiant + substitute
abbrev allServed (sons served : Nat) : Bool := decide (served = sons)

def inPassage (p : Person) : Bool :=
  if p = «simeon-b-qimhit» then decide ((words.drop 1).take 3 = ["בְשִׁמְעוֹן", "בֶּן", "קִמְחִית"]) else
  if p = «kimchit» then decide ((words.drop 37).take 1 = ["לְקִמְחִית"]) else
  false


def participant (p : Person) : Bool :=
  if p = «yehudah-son-of-kimchit» then decide ((words.drop 21).take 2 = ["יְהוּדָה", "אָחִיו"]) else
  false

theorem textualCase  :
    (participant «yehudah-son-of-kimchit» = true) ∧
    ((inPassage «simeon-b-qimhit» = true ∧
     inPassage «kimchit» = true ∧
     (words.drop 25).take 8 = ["אוֹתוֹ", "הַיּוֹם", "רָאָת", "אִימָּן", "שְׁנֵי", "בָנֶיהָ", "כֹּהֲנִים", "גְּדוֹלִים."]) ∧
    (highPriestsThatDay 1 1 = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «yehudah-son-of-kimchit» = true) ∧
    ((inPassage «simeon-b-qimhit» = true ∧
     inPassage «kimchit» = true ∧
     (words.drop 33).take 9 = ["שִׁבְעָה", "בָנִים", "הָיוּ", "לָהּ", "לְקִמְחִית", "וְכוּלָּן", "שִׁימְּשׁוּ", "בִכְהוּנָּה", "גְדוֹלָה."]) ∧
    (allServed 7 7 = true ∧ allServed 7 2 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KimhitsSonsInOneDay
