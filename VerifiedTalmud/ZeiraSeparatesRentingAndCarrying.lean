import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6:4:4. On Rabbi Zeira’s interpretation the praise addresses renting, the criticism carrying. No single act is then addressed by both judgments. For either activity the judgments have a common object exactly on the alternative reading that both reports refer to both acts. -/
namespace Talmud.ZeiraSeparatesRentingAndCarrying
open Catalog

def words : List String := ["תַּנֵּי.", "שְׁנַיִם", "שֶׁהָיוּ", "שׁוּתָּפִין", "בְּחָצֵר", "וּמֵת", "אֶחָד", "מֵהֶן.", "וְנָפַל", "הַבָּיִת", "יְרוּשָׁה", "לְאֶחָד", "מִן", "הַשּׁוּק.", "עַד", "שֶׁלֹּא", "חֲשֵׁיכָה", "הֲרֵי", "זֶה", "אוֹסֵר.", "מִשֶּׁחֲשֵׁיכָה", "אֵינוֹ", "אוֹסֵר.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "חִינְנָא.", "דְּבֵית", "שַׁמַּי", "הִיא.", "דְּבֵית", "שַׁמַּי", "אוֹמְרִים.", "אֵין", "מְבַטְּלִין", "רְשׁוּת", "מִשֶּׁתֶּחֱשָׁךְ.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "מְבַטְּלִין", "רְשׁוּת", "מִשֶּׁתֶּחֱשָׁךְ.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵירִבִּי", "בּוּן.", "מִכֵּיוָן", "שֶׁמֵּת", "אֵין", "בִּיטּוּל", "רְשׁוּת", "גָּדוֹל", "מִזֶּה.", "הֲרֵי", "שֶׁהָיָה", "לְאֶחָד", "מִן", "הַשּׁוּק", "בָּיִת", "עִמָּהֶן", "בֶּחָצֵר", "וָמֵת.", "וְנָפַל", "הַבָּיִת", "יְרוּשָׁה", "לְאֶחָד", "מֵהֶן.", "עַד", "שֶׁלֹּא", "חֲשֵׁיכָה", "הֲרֵי", "זֶה", "אוֹסֵר.", "מִשֶּׁחֲשֵׁיכָה", "אֵינוֹ", "אוֹסֵר.", "עוֹד", "הִיא", "דְּבֵית", "שַׁמַּי.", "דְּבֵית", "שַׁמַּי", "אוֹמְרִים.", "אֵין", "מְבַטְּלִין", "רְשׁוּת", "מִשֶּׁתֶּחֱשָׁךְ.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "מְבַטְּלִין", "רְשׁוּת", "מִשֶּׁתֶּחֱשָׁךְ.", "מָהוּ", "לְבַטֵּל", "רְשׁוּת", "מִשֶּׁתֶּחֱשָׁךְ.", "רִבִּי", "חִיָיה", "רִבִּי", "יָסָא", "רִבִּי", "אִימִּא", "סָלְקוֹן", "לְחַמְתָּה", "דְגָדֵר.", "שְׁאָלוּן", "לְרִבִּי", "חָמָא", "בַּר", "יוֹסֶף.", "וְשָׁרָא.", "שְׁמָעִין", "רִבִּי", "יוֹחָנָן", "וָמַר.", "יָפֶה", "עֲשִׂיתֶם.", "שָׁמַע", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "וָמַר.", "לֹא", "עֲשִׂיתֶם", "יָפֶה.", "מַה", "פְלִיגִין.", "רִבִּי", "זְעִירָא", "אָמַר.", "לֹא", "פְלִיגִין.", "מָאן", "דָּמַר.", "יָפֶה", "עֲשִׂיתֶם.", "שֶׁשְּׂכַרְתֶּם.", "וּמָאן", "דָּמַר.", "לֹא", "עֲשִׂיתֶם", "יָפֶה.", "שֶׁטִּילְטַלְתֵּם.", "רִבִּי", "בָּא", "אָמַר.", "פְלִִיגֵי.", "מָאן", "דָּמַר.", "יָפֶה", "עֲשִׂיתֶם.", "שֶׁשְּׂכַרְתֶּם", "וְשֶׁטִּילְטַלְתֵּם.", "מָאן", "דָּמַר.", "לֹא", "עֲשִׂיתֶם", "יָפֶה.", "לֹא", "שֶׁשְּׂכַרְתֶּם", "וְלֹא", "שֶׁטִּילְטַלְתֵּם."]

def yohanan (both rent : Bool) := both || rent
def lakish (both rent : Bool) := both || !rent

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 132).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 116).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 122).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 23).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «hinena-eruvin-gader» then decide ((words.drop 26).take 2 = ["רִבִּי", "חִינְנָא."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 45).take 4 = ["רִבִּי", "יוֹסֵה", "בֵירִבִּי", "בּוּן."]) else
  if p = «rabbi-chiyya» then decide ((words.drop 100).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-assi» then decide ((words.drop 102).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 104).take 2 = ["רִבִּי", "אִימִּא"]) else
  if p = «rebbi-hama-b-joseph» then decide ((words.drop 110).take 4 = ["לְרִבִּי", "חָמָא", "בַּר", "יוֹסֶף."]) else
  if p = «rabbi-abba» then decide ((words.drop 148).take 3 = ["רִבִּי", "בָּא", "אָמַר."]) else
  false

theorem textualCase (r : Bool) :
    (participant «rav-aha» = true ∧
     participant «hinena-eruvin-gader» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rebbi-hama-b-joseph» = true ∧
     participant «rabbi-abba» = true) ∧
    ((inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 139).take 3 = ["יָפֶה", "עֲשִׂיתֶם.", "שֶׁשְּׂכַרְתֶּם."] ∧
     (words.drop 144).take 4 = ["לֹא", "עֲשִׂיתֶם", "יָפֶה.", "שֶׁטִּילְטַלְתֵּם."]) ∧
    ((yohanan false r && lakish false r) = false ∧ (yohanan false r || lakish false r) = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b r : Bool) :
    (participant «rav-aha» = true ∧
     participant «hinena-eruvin-gader» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rebbi-hama-b-joseph» = true ∧
     participant «rabbi-abba» = true) ∧
    ((inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 154).take 4 = ["יָפֶה", "עֲשִׂיתֶם.", "שֶׁשְּׂכַרְתֶּם", "וְשֶׁטִּילְטַלְתֵּם."] ∧
     (words.drop 160).take 7 = ["לֹא", "עֲשִׂיתֶם", "יָפֶה.", "לֹא", "שֶׁשְּׂכַרְתֶּם", "וְלֹא", "שֶׁטִּילְטַלְתֵּם."]) ∧
    ((yohanan b r = true ∧ lakish b r = true) ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.ZeiraSeparatesRentingAndCarrying
