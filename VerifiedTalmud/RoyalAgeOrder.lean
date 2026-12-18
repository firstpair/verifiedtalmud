import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RoyalAgeOrder
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:2:24–25.
MODELING: Use the two-year age gap at a common date and first rank in kingship conditional on identifying the first in kingship as Jehoahaz. The English supplies an identification not explicit in the printed Hebrew here. Distinguish chronological seniority from accession priority. -/

def ages (p : Person) (younger : Nat) (elder : Nat) := p=«jehoiakim» ∧ elder=younger+2

def succession (p : Person) (jehoahazRank : Nat) (brotherRank : Nat) := p=«jehoahaz-of-judah» ∧ jehoahazRank=1 ∧ brotherRank>1

def attribution24 : List String := ["אֵין", "מוֹשְׁחִין", "אֶת", "הַמְּלָכִים", "אֶלָּא", "עַל", "גַּבֵּי", "הַמַּעַיָין.", "שֶׁנֶּאֱמַר", "וְהִרְכַּבְתֶּם", "אֶת", "שְׁלֹמֹה", "בְנִי", "וגו׳", "וּמָשַׁח", "אוֹתוֹ", "שָׁם", "צָדוֹק", "הַכֹּהֵן", "וְנָתָן", "הַנָּבִיא", "לְמֶלֶךְ", "עַל", "יִשְׂרָאֵל.", "אֵין", "מוֹשְׁחִין", "אֶת", "הַמְּלָכִים", "אֶלָּא", "מִפְּנֵי", "הַמַּחֲלוֹקֶת.", "מִפְּנֵי", "מַה", "נִמְשַׁח", "שְׁלֹמֹה.", "מִפְּנֵי", "מַחֲלוֹקָתוֹ", "שְׁלָּאֲדוֹנִיָּהוּ.", "וְיוֹאָשׁ", "מִפְּנֵי", "עֲתַלְיָה.", "וְיֵהוּא", "מִפְּנֵי", "יוֹרָם.", "לֹא", "כֵן", "כָּתוּב", "קוּם", "מְשָׁחֵהוּ", "כִּי", "זֶה", "הוּא.", "זֶה", "טָעוּן", "מְשִׁיחָה", "וְאֵין", "מַלְכֵי", "יִשְׂרָאֵל", "טְעוּנִין", "מְשִׁיחָה.", "וְלֹא", "יִאשִׁיָּהוּ", "גְּנָזוֹ.", "הָדָא", "אָמְרָה.", "בְּאַפֵּי", "בַּלְסָמוֹן", "נִמְשְׁחוּ.", "יוּאָחָז", "מִפְּנֵי", "יְהוֹיָקִים", "אָחִיו", "שֶׁהָיָה", "גָדוֹל", "מִמֶּנּוּ", "שְׁתֵּי", "שָׁנִים.", "אֵין", "מוֹשְׁחִין", "מְלָכִים", "אֶלָּא", "מִן", "הַקֶּרֶן.", "שָׁאוּל", "וְיֵהוּא", "נִמְשְׁחוּ", "מִן", "הַפָּךְ", "הָיְתָה", "מַלְכוּתָן", "מַלְכוּת", "עוֹבֶרֶת.", "דָּוִד", "וּשְׁלֹמֹה", "נִמְשְׁחוּ", "מִן", "הַקֶּרֶן", "הָיְתָה", "מַלְכוּתָן", "מַלְכוּת", "קַיֶימֶת.", "אֵין", "מוֹשְׁחִין", "מְלָכִים", "כֹּהֲנִים.", "רִבִּי", "יוּדָה", "עַנְתּוֹדְרַיָיה.", "עַל", "שֵׁם", "לֹא", "יָסוּר", "שֵׁבֶט", "מִיהוּדָה.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "לְמַעַן", "יַאֲרִיךְ", "יָמִים", "עַל", "מַמְלַכְתּוֹ", "הוּא", "וּבָנָיו", "בְּקֶרֶב", "כָּל", "יִשְׂרָאֵל.", "מַה", "כְתִיב", "בַּתְרֵיהּ.", "לֹא", "יִהְיֶה", "לַכֹּהֲנִים", "הַלְוִיִּם."]
def attribution25 : List String := ["וְהָכְתִיב", "הַבְּכוֹר", "יוֹחָנָן.", "הַבְּכוֹר", "לַמַּלְכוּת.", "וְהָכְתִיב", "הַשְּׁלִישִׁי", "צִדְקִיָּהוּ", "הָרְבִיעִי", "שַׁלּוּם.", "שְׁלִישִׁי", "לַמַּלְכוּת.", "רְבִיעִי", "לְתוֹלֶדֶת.", "צִדְקִיָּהוּ", "שֶׁצִּידֵּק", "עָלָיו", "אֶת", "הַדִּין.", "שַׁלּוּם", "שֶׁבְּיָמָיו", "שָׁלְמָה", "מַלְכוּת", "בֵּית", "דָּוִד.", "לָא", "שַׁלּוּם", "הֲוָה", "שְׁמֵיהּ", "וְלָא", "צִדְקִיָּה", "הֲוָה", "שְׁמֵיהּ", "אֶלָּא", "מַתַּנְיָיה.", "הָדָא", "הִיא", "דִכְתִיב", "וַיַּמְלֵךְ", "מֶלֶךְ", "בָּבֶל", "אֶת", "מַתַּנְיָה", "דּוֹדוֹ", "תַּחְתָּיו", "וגו׳."]

def participant (p : Person) : Bool :=
  if p = «king-solomon» then decide ((attribution24.drop 11).take 2 = ["שְׁלֹמֹה", "בְנִי"]) else
  if p = «zadok-the-priest» then decide ((attribution24.drop 17).take 2 = ["צָדוֹק", "הַכֹּהֵן"]) else
  if p = «natan» then decide ((attribution24.drop 19).take 2 = ["וְנָתָן", "הַנָּבִיא"]) else
  if p = «adoniah» then decide ((attribution24.drop 37).take 1 = ["שְׁלָּאֲדוֹנִיָּהוּ."]) else
  if p = «joash-(king-of-judah)» then decide ((attribution24.drop 38).take 1 = ["וְיוֹאָשׁ"]) else
  if p = «athaliah» then decide ((attribution24.drop 40).take 1 = ["עֲתַלְיָה."]) else
  if p = «yehu» then decide ((attribution24.drop 41).take 2 = ["וְיֵהוּא", "מִפְּנֵי"]) else
  if p = «yehoram-(king-of-israel)» then decide ((attribution24.drop 43).take 1 = ["יוֹרָם."]) else
  if p = «josiah» then decide ((attribution24.drop 61).take 1 = ["יִאשִׁיָּהוּ"]) else
  if p = «king-saul» then decide ((attribution24.drop 83).take 1 = ["שָׁאוּל"]) else
  if p = «king-david» then decide ((attribution24.drop 92).take 2 = ["דָּוִד", "וּשְׁלֹמֹה"]) else
  if p = «rebbi-yudan-antordiyya» then decide ((attribution24.drop 105).take 3 = ["רִבִּי", "יוּדָה", "עַנְתּוֹדְרַיָיה."]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution24.drop 115).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא."]) else
  if p = «zedekiah» then decide ((attribution25.drop 14).take 2 = ["צִדְקִיָּהוּ", "שֶׁצִּידֵּק"]) else
  if p = «nebuchadnezzar» then decide ((attribution25.drop 39).take 2 = ["מֶלֶךְ", "בָּבֶל"]) else
  false

theorem reversedOrders (younger : Nat) (elder : Nat) (jehoahazRank : Nat) (brotherRank : Nat) : (participant «king-solomon» = true ∧
     participant «zadok-the-priest» = true ∧
     participant «natan» = true ∧
     participant «adoniah» = true ∧
     participant «joash-(king-of-judah)» = true ∧
     participant «athaliah» = true ∧
     participant «yehu» = true ∧
     participant «yehoram-(king-of-israel)» = true ∧
     participant «josiah» = true ∧
     participant «king-saul» = true ∧
     participant «king-david» = true ∧
     participant «rebbi-yudan-antordiyya» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «zedekiah» = true ∧
     participant «nebuchadnezzar» = true) ∧
    (ages «jehoiakim» younger elder → succession «jehoahaz-of-judah» jehoahazRank brotherRank → younger<elder ∧ jehoahazRank<brotherRank ∧ ¬(elder>younger → brotherRank<jehoahazRank)) := by
  refine ⟨by decide, ?_⟩
  unfold ages succession at *
  grind

theorem persistentSeniority (younger : Nat) (elder later : Nat) : (participant «king-solomon» = true ∧
     participant «zadok-the-priest» = true ∧
     participant «natan» = true ∧
     participant «adoniah» = true ∧
     participant «joash-(king-of-judah)» = true ∧
     participant «athaliah» = true ∧
     participant «yehu» = true ∧
     participant «yehoram-(king-of-israel)» = true ∧
     participant «josiah» = true ∧
     participant «king-saul» = true ∧
     participant «king-david» = true ∧
     participant «rebbi-yudan-antordiyya» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «zedekiah» = true ∧
     participant «nebuchadnezzar» = true) ∧
    (ages «jehoiakim» younger elder → elder+later-(younger+later)=2) := by
  refine ⟨by decide, ?_⟩
  unfold ages at *
  grind

end Talmud.RoyalAgeOrder
