import VerifiedTalmud.Catalog
/-! 8:3:6. The examples of contested accession and the separate restriction on priestly kings. The tests do not claim a complete law of succession. -/
namespace Talmud.JudahAndRoyalSuccession
open Catalog

def words : List String := ["אֵין", "מוֹשְׁחִין", "אֶת", "הַמְלָכִים", "אֶלָּא", "עַל", "גַּבֵּי", "הַמַּעֲיָין.", "שֶׁנֶּאֱמַר", "וְהִרְכַּבְתֶּם", "אֶת", "שְׁלֹמֹה", "בְנִי", "עַל", "הַפִּרְדָה", "אֲשֶׁר", "לִי", "וְהוֹרַדְתֶּם", "אוֹתוֹ", "אֶל", "גִּיחוֹן", "וּמָשַׁח", "אוֹתוֹ", "שָׁם", "צָדוֹק", "הַכֹּהֵן", "וְנָתָן", "הַנָּבִיא", "וגו׳.", "אֵין", "מוֹשְׁחִין", "מְלָכִים", "אֶלָּא", "מִפְּנֵי", "הַמַּחֲלוֹקֶת.", "מִפְּנֵי", "מַה", "נִמְשַׁח", "שְׁלֹמֹה.", "מִפְּנֵי", "מָחֲלוֹקָתוֹ", "שֶׁלָּאֲדוֹנִיָּהוּ.", "יוֹאָשׁ.", "מִפְּנֵי", "עֲתַלְיָה.", "יֵהוּא", "מִפְּנֵי", "יוֹרָם.", "לֹא", "כֵן", "כָּתוּב", "קוּם", "מָשְׁחֵהוּ", "כִּי", "זֶה", "הוּא.", "זֶה", "טָעוּן", "מְשִׁיחָה", "וְאֵין", "מַלְכֵי", "יִשְׂרָאֵל", "טְעוּנִין", "מְשִׁיחָה.", "[אֶלָּא]", "יְהוֹאָחָז", "מִפְּנֵי", "יְהוֹיָקִים", "אָחִיו", "שֶׁהָיָה", "גָדוֹל", "מִמֶּנּוּ", "שְׁתֵּי", "שָׁנִים.", "וְלֹא", "יֹאשִיָּהוּ", "גְנָזוֹ.", "הָדָא", "אָמְרָה.", "בַּאֲפַרְסְמוֹן", "מָשְׁחוּ.", "אֵין", "מוֹשְׁחִין", "אֶת", "הַמְלָכִים", "אֶלָּא", "מִן", "הַקֶּרֶן.", "שָׁאוּל", "וְיֵהוּא", "נִמְשְׁחוּ", "מִן", "הַפַּךְ.", "שֶׁהָיְתָה", "מַלְכוּתָן", "מַלְכוּת", "עוֹבֶרֶת.", "דָּוִד", "וּשְׁלֹמֹה", "נִמְשְׁחוּ", "מִן", "הַקֶּרֶן.", "שֶׁהָיְתָה", "מַלְכוּתָן", "מַלְכוּת", "קַיֶימֶת.", "אֵין", "מוֹשְׁחִין", "מְלָכִים", "כֹּהֲנִים.", "אָמַר", "רִבִּי", "יוּדָן", "עַנְתּוֹדְרוּיָה.", "עַל", "שֵׁם", "לֹא", "יָסוּר", "שֵׁבֶט", "מִיהוּדָה.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "אָדָא.", "עַל", "שֵׁם", "לְמַעַן", "יַאֲרִיךְ", "יָמִים", "עַל", "מַמְלַכְתּוֹ", "הוּא", "וּבָנָיו", "בְּקֶרֶב", "יִשְׂרָאֵל.", "מַה", "כְתִיב", "בַּתְרֵיהּ.", "לֹא", "יִהְיֶה", "לַכֹּהֲנִים", "הַלְוִיִּם."]

def rival (p : Person) : Option Person :=
  if p = «king-solomon» then some «adoniah» else if p = «jehoahaz-of-judah» then some «jehoiakim» else none
def admissible (dispute priest : Bool) := dispute && !priest
def horn (p : Person) := decide (p = «king-david» ∨ p = «king-solomon»)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yudan-antordiyya» then decide ((words.drop 111).take 3 = ["רִבִּי", "יוּדָן", "עַנְתּוֹדְרוּיָה."]) else
  if p = «king-solomon» then decide ((words.drop 37).take 2 = ["נִמְשַׁח", "שְׁלֹמֹה."]) else
  if p = «adoniah» then decide ((words.drop 41).take 1 = ["שֶׁלָּאֲדוֹנִיָּהוּ."]) else
  if p = «jehoahaz-of-judah» then decide ((words.drop 65).take 1 = ["יְהוֹאָחָז"]) else
  if p = «jehoiakim» then decide ((words.drop 67).take 1 = ["יְהוֹיָקִים"]) else
  if p = «king-david» then decide ((words.drop 97).take 2 = ["דָּוִד", "וּשְׁלֹמֹה"]) else
  if p = «king-saul» then decide ((words.drop 88).take 2 = ["שָׁאוּל", "וְיֵהוּא"]) else
  false

theorem rivals  :
    (inPassage «king-solomon» = true ∧
     inPassage «adoniah» = true ∧
     inPassage «jehoahaz-of-judah» = true ∧
     inPassage «jehoiakim» = true ∧
     (words.drop 39).take 3 = ["מִפְּנֵי", "מָחֲלוֹקָתוֹ", "שֶׁלָּאֲדוֹנִיָּהוּ."] ∧
     (words.drop 65).take 9 = ["יְהוֹאָחָז", "מִפְּנֵי", "יְהוֹיָקִים", "אָחִיו", "שֶׁהָיָה", "גָדוֹל", "מִמֶּנּוּ", "שְׁתֵּי", "שָׁנִים."]) ∧
    (rival «king-solomon» = some «adoniah» ∧ rival «jehoahaz-of-judah» = some «jehoiakim» ∧ rival «king-solomon» ≠ rival «jehoahaz-of-judah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem dynasties  :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 88).take 5 = ["שָׁאוּל", "וְיֵהוּא", "נִמְשְׁחוּ", "מִן", "הַפַּךְ."] ∧
     (words.drop 97).take 5 = ["דָּוִד", "וּשְׁלֹמֹה", "נִמְשְׁחוּ", "מִן", "הַקֶּרֶן."]) ∧
    ([«king-saul»,«king-david»,«king-solomon»].filter horn = [«king-david»,«king-solomon»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem constraint (d p : Bool) :
    (inPassage «rebbi-yudan-antordiyya» = true ∧
     (words.drop 29).take 6 = ["אֵין", "מוֹשְׁחִין", "מְלָכִים", "אֶלָּא", "מִפְּנֵי", "הַמַּחֲלוֹקֶת."] ∧
     (words.drop 106).take 4 = ["אֵין", "מוֹשְׁחִין", "מְלָכִים", "כֹּהֲנִים."] ∧
     (words.drop 116).take 4 = ["לֹא", "יָסוּר", "שֵׁבֶט", "מִיהוּדָה."]) ∧
    (admissible d p = true ↔ d = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.JudahAndRoyalSuccession
