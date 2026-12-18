import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BrineRatios
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 10:5:1–3.
MODELING: Take Judah’s quarter as a quarter-log in a two-seah keg, and test the reading of Yose’s sixteenth as a fraction of the keg. Parameterize the logs per seah because the original has fourteen where the English proposes twenty-four. The separate weight argument is left open. -/

def forbidden (p : Person) (logs q : Nat) :=
  (p=«rabbi-yehudah-b-ilai» ∧ 1≤q) ∨
  (p=«rabbi-yose-b-chalafta» ∧ 8*logs≤16*q)

def attribution1 : List String := ["משנה:", "דָּג", "טָמֵא", "שֶׁכְּבָשׁוֹ", "עִם", "דָּג", "טָהוֹר", "וְכָל", "גָּרָב", "שֶׁהוּא", "מַחֲזִיק", "סְאָתַיִם", "אִם", "יֵשׁ", "בּוֹ", "מִשְׁקַל", "עֲשָׂרָה", "זוּזֵי", "בִּיהוּדָה", "שֶׁהֵן", "חָמֵשׁ", "סְלָעִים", "בַּגָּלִיל", "דָּג", "טָמֵא", "צִירוֹ", "אָסוּר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "רְבִיעִית", "בְּסָאתַיִם.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "אֶחָד", "מִשִּׁשָּׁה", "עֶשְׂרֵה", "שֶׁבּוֹ.", "חֲגָבִים", "טְמֵאִים", "שֶׁנִּכְבְשׁוּ", "עִם", "חֲגָבִים", "טְהוֹרִים", "לֹא", "פָסְלוּ", "אֶת", "צִירָן.", "הֵעִיד", "רִבִּי", "צָדוֹק", "עַל", "צִיר", "חֲגָבִים", "טְמֵאִים", "שֶׁהוּא", "טָהוֹר."]
def attribution2 : List String := ["הלכה:", "תַּנֵּי", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "דְּבַר", "דְּלָיָה", "דָּג", "טָהוֹר", "טָפֵל", "שֶׁכְּבָשׁוֹ", "עִם", "דָּג", "טָמֵא", "מְלִיחַ", "אָסוּר.", "וְהָתַנֵּי", "רִבִּי", "חִיָיה", "מַדִיחוֹ", "וּמוּתָּר.", "אָמַר", "רִבִּי", "מָנָא", "מָאן", "דְּאָמַר", "מוּתָּר", "בְּשֶׁכְּבָשָׁן", "שְׁתֵּיהֶן", "כְּאַחַת.", "מָאן", "דְּאָמַר", "אָסוּר", "בְּשֶׁכְּבָשָׁן", "זֶה", "אַחַר", "זֶה.", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן", "דְּתַנִּינָן", "אוֹ", "בְמֵי", "תְרוּמָה", "אָסוּר", "לֹא", "בִּשֶׁכְּבָשָׁן", "זֶה", "אַחַר", "זֶה."]
def attribution3 : List String := ["וְכָל", "גָּרָב", "שֶׁמַּחֲזִיק", "סְאָתַיִם.", "כַּמָּה", "סְאָתָה", "עָבְדָא", "עֲשָׂרָה", "וְאַרְבָּעָה", "לוֹגִין.", "וְכַמַּה", "לוֹגָא", "עֲבִיד", "תַּרְתֵּין", "לִיטְרִין.", "וְכַמָּה", "לִיטְרָא", "עָבְדָא", "מֵאָה", "זִינִין", "נִמְצָא", "כָּל", "זִין", "וְזִין", "אַחַת", "מִתֵּשַׁע", "מֵאוֹת", "וְשִׁשִּׁים.", "הוֹרֵי", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "בְּעַכְבָּרָא", "חַד", "לְאֶלֶף."]

def participant (p : Person) : Bool :=
  if p = «rabbi-tzadok-(i)» then decide ((attribution1.drop 50).take 2 = ["רִבִּי", "צָדוֹק"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution2.drop 2).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «bar-dalaiah» then decide ((attribution2.drop 6).take 2 = ["דְּבַר", "דְּלָיָה"]) else
  if p = «rabbi-chiyya» then decide ((attribution2.drop 18).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «mana-salted-fish» then decide ((attribution2.drop 23).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution3.drop 29).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  false

theorem gap (l q : Nat) :
    (participant «rabbi-tzadok-(i)» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «bar-dalaiah» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «mana-salted-fish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((forbidden «rabbi-yehudah-b-ilai» l q ∧ ¬forbidden «rabbi-yose-b-chalafta» l q) ↔
    0<q ∧ 2*q<l) := by
  refine ⟨by decide, ?_⟩
  have n : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [forbidden,n,Ne.symm n]
  omega

theorem textual (q : Nat) :
    (participant «rabbi-tzadok-(i)» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «bar-dalaiah» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «mana-salted-fish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((forbidden «rabbi-yose-b-chalafta» 14 q ∧ ¬forbidden «rabbi-yose-b-chalafta» 24 q) ↔
    7≤q ∧ q<12) := by
  refine ⟨by decide, ?_⟩
  have n : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [forbidden,n]
  omega

theorem weightCheck (l : Nat) :
    (participant «rabbi-tzadok-(i)» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «bar-dalaiah» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «mana-salted-fish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (2*l*2*100=960*10 ↔ l=24) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BrineRatios
