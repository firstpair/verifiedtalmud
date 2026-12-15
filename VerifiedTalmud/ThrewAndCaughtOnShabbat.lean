import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:1:14. The flags mark that another person caught it and that he snatched it from its course. Rebbi Samuel in the name of Rebbi Zeˋira: the Mishnah exempts only when the other snatched it; if he simply caught it the thrower is liable. Rebbi Joḥanan asks about catching one’s own throw, and Rebbi Yudan explains his question. The number counts the people who performed the labor. One who acts alone is liable; two or three who act together are exempt. Rebbi Ḥiyya bar Ada (written חייא) is linked to the catalog’s Rebbi Ḥiyya bar Ada (חייה), an assumed identification. -/
namespace Talmud.ThrewAndCaughtOnShabbat
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "בָּעֵי.", "הָיָה", "עוֹמֵד", "בִּרְשׁוֹת", "הָרַבִּים", "וְזָרַק", "וְקִידֵּם", "וּקְלָטָהּ.", "מָהוּ.", "וְלָאו", "מַתְנִיתָא", "הִיא.", "קְלָטָהּ", "אַחֵר", "קְלָטָהּ", "כֶּלֶב", "אוֹ", "שֶׁנִּשְׂרְפָה.", "פָּטוּר.", "רִבִּי", "שְׁמוּאֵל", "בְשֵׁם", "רִבִּי", "זְעִירָא.", "בְּחוֹטֵף", "כֵּן.", "הָא", "אִם", "קָלָט", "חַיָיב.", "מַה", "בֵין", "נָחָה", "לָאָרֶץ", "לְנָחָה", "לְתוֹךְ", "יָדוֹ.", "תַּמָּן", "לָמָּה", "הוּא", "חַיָיב.", "תַּמָּן", "הוּא", "זָרַק", "וְאַחֵר", "קִיבֵּל.", "בְּרַם", "הָכָא", "הוּא", "זָרַק", "הוּא", "קִיבֵּל.", "וּתְהֵא", "פְשִׁיטָא", "לֵיהּ", "שֶׁהוּא", "פָטוּר.", "אִילּוּ", "זָרַק", "בִּימִין", "וְהוֹצִיא", "וְקָלַט", "בִּשְׂמֹאל", "שֶׁמָּא", "אֵינוֹ", "חַיָיב", "מְִן", "הָדֵין", "פִּיו.", "וּפִיו", "לָאו", "כְּאַחֵר", "הוּא.", "וָכָא", "שְׂמֹאלוֹ", "כְאַחֵר", "הוּא.", "אָמַר", "רִבִּי", "יוּדָן.", "פְּשִׁיטָא", "לֵיהּ", "לְרִבִּי", "יוֹחָנָן", "שֶׁזָּרַק", "בִּימִין", "וְקָלַט", "בִּשְׂמֹאל", "שֶׁהוּא", "חַיָיב.", "וּמַה", "צְרִיכָה", "לֵיהּ.", "בְּזוֹרֵק", "בִּימִין", "וְקָלַט", "בִּימִין.", "רַבָּנִין", "דְּקַיְסָרִין.", "רִבִּי", "שַׁמַּי", "בְשֵׁם", "רִבִּי", "אָחָא.", "אֲפִילוּ", "זָרַק", "בִּימִין", "וְקָלַט", "בִּשְׂמֹאל", "צְרִיכָה", "לֵיהּ", "חַיָיב.", "אִין", "תֵּימַר", "פִּיו.", "וּפִיו", "כֵּיוָן", "שֶׁאֲכָלָהּ", "כְּאַחֵר", "הִיא.", "בְּרַם", "הָכָא", "יָדוֹ", "כְאַחֵר", "הוּא.", "רִבִּי", "מָנָא", "בָעֵי.", "מֵעַתָּה", "הוֹצִיא", "כִגְרוֹגֶרֶת", "בִּשְׁתֵּי", "יָדָיו", "יְהֵא", "פָטוּר", "מִשּׁוּם", "שְׂנַיִם", "שֶׁעָשׂוּ", "מְלָאכָה", "אַחַת.", "אָמַר", "לֵיהּ", "רִבִּי", "חִיָיא", "בַּר", "אָדָא.", "וָדָא", "הִיא", "בַּעֲשׂוֹתָהּ.", "וְלֹא", "כֵן", "תַּנֵּי.", "יָחִיד", "שֶׁעֲשָׂאָהּ", "חַיָיב.", "שְׁנַיִם", "שְׁלֹשָׁה", "שֶׁעָשׂוּ", "פְטוּרִין."]

abbrev throwerLiable (otherCaught snatched : Bool) := !otherCaught || !snatched
abbrev liableForAct (doers : Nat) : Bool := decide (doers = 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-samuel» then decide ((words.drop 21).take 2 = ["רִבִּי", "שְׁמוּאֵל"]) else
  if p = «rav-zera» then decide ((words.drop 24).take 2 = ["רִבִּי", "זְעִירָא."]) else
  if p = «rabbi-yudan» then decide ((words.drop 80).take 2 = ["רִבִּי", "יוּדָן."]) else
  if p = «rebbi-hiyya-b-ada» then decide ((words.drop 144).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "אָדָא."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-samuel» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yudan» = true ∧
     inPassage «rebbi-hiyya-b-ada» = true ∧
     (words.drop 21).take 6 = ["רִבִּי", "שְׁמוּאֵל", "בְשֵׁם", "רִבִּי", "זְעִירָא.", "בְּחוֹטֵף"]) ∧
    (throwerLiable true true = false ∧ throwerLiable true false = true ∧ throwerLiable false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-samuel» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yudan» = true ∧
     inPassage «rebbi-hiyya-b-ada» = true ∧
     (words.drop 157).take 3 = ["שְׁנַיִם", "שְׁלֹשָׁה", "שֶׁעָשׂוּ"]) ∧
    (liableForAct 1 = true ∧ liableForAct (n + 2) = false) := by
  refine ⟨by decide, ?_⟩
  simp [liableForAct]

end Talmud.ThrewAndCaughtOnShabbat
