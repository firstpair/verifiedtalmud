import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PlotWidths
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 7:1:2.
MODELING: Compare only the two proposed widths. Use inclusive maxima, integer handbreadths, and an explicit conversion for a cubit. Hold all other field conditions fixed and avoid deciding the later questions about shape. -/

def withinWidth (p : Person) (c w : Nat) :=
  (p = «rabbi-haggai» ∧ w ≤ 4*c) ∨ (p = «rebbi-yose-b-rebbu-abun» ∧ w ≤ 10)

def attribution2 : List String := ["הלכה:", "הָאוֹמֵר", "לַחֲבֵירוֹ", "בֵּית", "כּוֹר", "עָפָר", "אֲנִי", "מוֹכֵר", "לָךְ", "כול׳.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "וּבִלְבַד", "בִּמְעוּטֵי", "שָׂדֵהוּ", "בְּמוּבְלָעִים", "בָּהּ.", "וּבְסֶלַע", "שֶׁשִּׁילֻּחוֹ", "בֵּית", "רוֹבַע", "אֵין", "נִמְדָּד", "עִמָּהּ.", "שֶׁבְּאֶמְצָע", "נִמְדָּד.", "שֶׁבְּצַד", "אֵין", "נִמְדָּד.", "אֵי", "זֶהוּ", "צַד", "וְאֵי", "זֶהוּ", "אֶמְצָע.", "דְּבֵית", "רִבִּי", "יַנַּאי", "אָמְרֵי.", "כָּל", "שֶׁמַּחֲרֵישָׁה", "סוֹבַבְתּוּ", "זֶהוּ", "אֶמְצָע.", "אֵין", "הַמַּחֲרֵישָׁה", "סוֹבַבְתּוּ", "זֶהוּ", "הַצַּד.", "אָתָא", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הָיָה", "רוּבָּהּ", "מִצַּד", "אֶחָד", "שֶׁאִם", "תְּפַזְּרֶנָּה", "וְיֵשׁ", "לָהּ", "מִיעוּט", "נִמְדָּד", "עִמָּהּ.", "רְחָבִין", "כַּמָּה.", "רִבִּי", "חַגַּי", "אָמַר.", "עַד", "אַרְבַּע", "אַמּוֹת.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "אָמַר.", "עַד", "י̇", "טְפָחִים.", "הָיָה", "שָׁם", "נֶקַע", "אֶחָד", "עָמוֹק", "י̇", "טְפָחִים", "וְאֵין", "בּוֹ", "ד̇", "מָהוּ.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "דָּמַר", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "וּבִלְבַד", "בְּמִיעוּט", "הַשָּׂדֶה", "וּבְמוּבְלָעִין", "בָּהּ.", "וּבְסֶלַע", "שֶׁשִּׁילֻּחוֹ", "בֵּית", "רוֹבַע", "אֵין", "נִמְדָּד", "עִמָּהּ.", "הָיָה", "חָלוּק", "נִמְדָּד", "עִמָּהּ.", "הָדָא", "אָמְרָה.", "הָיָה", "רוּבָּהּ", "מִצַּד", "אֶחָד", "שֶׁאִם", "תְּפַזְּרֶנָּה", "וְיֵשׁ", "בָּהּ", "מִיעוּט", "אֵין", "נִמְדָּד", "עִמָּהּ.", "הָיָה", "שָׁם", "נֶקַע", "אֶחָד", "אָרוֹךְ", "וְהוּא", "מִסְתַּלֵּק", "לְבֵית", "רוֹבַע.", "רִבִּי", "חִיָיה", "בַּר", "וָוא", "שָׁאַל.", "הָיָה", "עָשׂוּי", "כְּמִין", "מַקְלוֹת", "נִמְדָּד", "עִמָּהּ", "אִי", "לֹא.", "רִבִּי", "יוּדָן", "בַּר", "יִשְׁמָעֵאל", "שָׁאַל.", "הָיָה", "עָשׂוּי", "כְּמִין", "טַבֶּלִּיּוֹת", "שֶׁל", "שַׁיִישׁ", "נִמְדָּד", "עִמָּהּ", "אִי", "לֹא.", "רִבִּי", "יִצְחָק", "בַּר", "טֶבֶלַיי", "שָׁאַל.", "הָיָה", "עָשׂוּי", "כְּמִין", "קַתֶדְרִיּוֹת", "מִמְּקוֹם", "דּוֹפָנוֹ", "הוּא", "מוֹדֵד", "אוֹ", "מִמָּקוֹם", "שִׁיפּוּעוֹ", "מוֹדֵד.", "רַב", "הוּנָא", "בְשֵׁם", "רַב", "[רִבִּי]", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "וְהוּא", "שֶׁיְּהֵא", "שָׁם", "בֵּית", "ד̇", "כּוֹר", "עָפָר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution2.drop 9).take 3 = ["כול׳.", "רִבִּי", "יָסָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 12).take 5 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "וּבִלְבַד", "בִּמְעוּטֵי"]) else
  if p = «the-house-of-rebbi-yanna» then decide ((attribution2.drop 38).take 3 = ["דְּבֵית", "רִבִּי", "יַנַּאי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution2.drop 143).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "וָוא"]) else
  false

theorem gap (c w : Nat) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «the-house-of-rebbi-yanna» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    ((withinWidth «rabbi-haggai» c w ∧ ¬ withinWidth «rebbi-yose-b-rebbu-abun» c w) ↔
      10 < w ∧ w ≤ 4*c) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-haggai» ≠ «rebbi-yose-b-rebbu-abun» := by decide
  simp [withinWidth,h,Ne.symm h]
  <;> omega

theorem conversion (c : Nat) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «the-house-of-rebbi-yanna» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    ((∃ w, withinWidth «rabbi-haggai» c w ∧ ¬ withinWidth «rebbi-yose-b-rebbu-abun» c w) ↔
    3 ≤ c) := by
  refine ⟨by decide, ?_⟩
  simp only [gap]
  constructor
  · rintro ⟨w,_,_⟩
    omega
  · intro h
    exact ⟨11,by omega⟩

theorem six (w : Nat) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «the-house-of-rebbi-yanna» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    ((withinWidth «rabbi-haggai» 6 w ∧ ¬ withinWidth «rebbi-yose-b-rebbu-abun» 6 w) ↔
      11 ≤ w ∧ w ≤ 24) := by
  refine ⟨by decide, ?_⟩
  rw [(gap _ _).2]
  omega

end Talmud.PlotWidths
