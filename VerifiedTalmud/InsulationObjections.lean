import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 4:1:6. Phineas son of Hanina challenges a cause that would also cover other storage. Compare 4:1:7–8 on headroom and decay.
MODEL: A general explanation must predict both the positive and negative instances if those instances are assumed. Use independent conditional tests for the other two cases.
-/
namespace Talmud.InsulationObjections
open Catalog

def ratsAlone (v : Person) (produce other : Prop) :=
  v = «rebbi-phineas-b-rebbi-hanina» ∧ (produce → other)

def attribution6 : List String := ["כָּל", "דָּבָר", "שֶׁמַּרְחִיקִין", "אוֹתוֹ", "מִן", "הַכּוֹתֶל", "אָסוּר", "לִטָמוֹן", "בּוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מִן", "מַה", "דְתַנִּינָן.", "תֶּבֶן", "טוֹמְנִין", "בּוֹ.", "הָדָא", "אָמְרָה.", "אֵין", "מַרְחִיקִין", "אוֹתוֹ", "מִן", "הַכּוֹתֶל.", "הָתִיב", "רִבִּי", "חַגַּיי.", "וְהָתַנֵּי.", "וְהַמַּשְׂכִּיר", "בַּיִת", "לַחֲבֵירוֹ", "לֹא", "יַעֲשֶׂנּוּ", "אוֹצַר", "שֶׁל", "תְּבוּאָה.", "לֵיידָא", "מִילָּה.", "לֹא", "מִפְּנֵי", "הַמּוֹץ.", "אָמַר", "רִבִּי", "חֲנַנְיָה.", "מִפְּנֵי", "הָעַכְבָּרִים.", "אָמַר", "רִבִּי", "פִינְחָס", "בֵּירִבִּי", "חֲנִינָה.", "אִם", "מִפְּנֵי", "הָעַכְבָּרִים", "נִיתְנֵי", "אֲפִילוּ", "אוֹצַר", "שֶׁלְּכָל", "דָּבָר.", "הֲוֵי", "יְאוּת", "קַשִּׁי", "רִבִּי", "חַגַּיי.", "אֹתִיב", "רִבִּי", "שַׁמַּי.", "הֲרֵי", "סְלָעִים", "מַרְחִיק", "אוֹתָן", "מִן", "הַכּוֹתֶל.", "מֵעַתָּה", "אָסוּר", "לִטְמוֹן", "בָּהֶן.", "אָמַר", "רִבִּי", "יוֹסֵי.", "לֹא", "שֶׁהַסְּלָעִים", "מַרְתִּיחִין", "אֶלָא", "שֶׁהֵן", "עוֹשִׂין", "חֲלוּדָה", "וְהֵן", "מַלְקִין", "אַרְעִיתוֹ", "שֶׁלְּכוֹתֶל.", "וְהָא", "תַנֵּי.", "אֵין", "טוֹמְנִין", "בִּסְלָעִים.", "תִּיפְתָּר", "בִּסְלָעִים", "שֶׁלְּכֶסֶף.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "טוֹמְנִין", "בִּסְלָעִים.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "טוֹמְנִין.", "אַמַר", "רַב", "חִסְדָּא.", "מָאן", "דָּמַר.", "טוֹמְנִין.", "בְּשֶׁלְּזָהָב", "שֶׁלְנְחוֹשֵׁת.", "וּמָאן", "דָּמַר.", "אֵין", "טוֹמְנִין.", "בִּסְלָעִים", "שֶׁלְּכֶסֶף."]
def attribution7 : List String := ["לֹא", "סוֹף", "דָּבָר", "לַחִין.", "אֲפִילוּ", "יְבֵישִׁין", "שֶׁנִּתְלַחְלְחוּ.", "מִן", "אִילֵּין", "מוּכִּין.", "וּמוּכִּין", "לֹא", "כִיבֵישִׁין", "שֶׁנִּתְלַחְלְחוּ", "הֵן.", "רִבִּי", "יוֹחָנָן", "בַּר", "שִׁילָא", "הָדָא", "אָמְרָה.", "הָהֵן", "דִּכְמַר", "איידה", "צָרִיךְ", "מַחְסַרְתֵּיהּ", "צִיבְחַד", "דְּהוּא", "אֲתִי", "מֵיסַב", "וְהִיא", "שָׁפְכָה", "וּמִרְתָּחָה.", "תַּמָּן", "תַּנִּינָן.", "כֵּן", "בְּגֶפֶת", "חֲדָשָׁה.", "אֲבָל", "בִּישָׁנָה", "טָהוֹר.", "וְאֵי", "זוֹ", "הִיא", "חֲדָשָׁה", "וְאֵי", "זוֹ", "הִיא", "יְשָׁנָה.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "חֲדָשָׁה", "בְתוֹךְ", "י״ב", "חוֹדֶשׁ.", "יְשָׁנָה", "לְאַחַר", "י״ב", "חוֹדֶשׁ."]
def attribution8 : List String := ["טוֹמְנִין", "בַּכְּסוּת", "וּבַפֵּירוֹת", "וּבְכַנְפֵי", "יוֹנָה.", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "יִרְמְיָה", "בַּר", "חֲנִינָה.", "הָדָא", "דְתֵימַר", "בּשֶׁלֹּא", "רָבַת", "רַקָבוֹבִיתָן.", "אֲבָל", "רָבַת", "רַקָבוֹבִיתָן", "אָסוּר", "לִטְמוֹן", "בָּהֶן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution6.drop 9).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי.", "מִן"]) else
  if p = «rabbi-haggai» then decide ((attribution6.drop 25).take 3 = ["הָתִיב", "רִבִּי", "חַגַּיי."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution6.drop 43).take 2 = ["רִבִּי", "חֲנַנְיָה."]) else
  if p = «rebbi-shammai» then decide ((attribution6.drop 66).take 2 = ["רִבִּי", "שַׁמַּי."]) else
  if p = «rav-chisda» then decide ((attribution6.drop 111).take 2 = ["רַב", "חִסְדָּא."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution7.drop 49).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 54).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution8.drop 5).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  false

theorem overbroad (general : Prop) (h : ratsAlone «rebbi-phineas-b-rebbi-hanina» True general) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-shammai» = true ∧
     participant «rav-chisda» = true) ∧
    (¬ general → False) := by
  refine ⟨by decide, ?_⟩
  exact fun no => no (h.2 trivial)

theorem missingPremise :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-shammai» = true ∧
     participant «rav-chisda» = true) ∧
    (∃ other, ratsAlone «rebbi-phineas-b-rebbi-hanina» True other) := by
  refine ⟨by decide, ?_⟩
  exact ⟨True,rfl,fun _ => trivial⟩

def headroom (v : Person) (volume capacity : Nat) :=
  v = «rebbi-johanan-b-shila» ∧ volume < capacity

theorem capacity (v cap : Nat) : (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (headroom «rebbi-johanan-b-shila» v cap ↔
    ∃ spill, 0 < spill ∧ v + spill ≤ cap) := by
  refine ⟨by decide, ?_⟩
  simp only [headroom,eq_self,true_and]
  constructor
  · exact fun h => ⟨1,by omega⟩
  · rintro ⟨n,h⟩
    omega

def allowed (v : Person) (listed decayed : Prop) :=
  v = «rebbi-jeremiah-b-hanina» ∧ listed ∧ ¬ decayed

theorem qualifying (l d : Prop) :
    (participant «rabbi-yehudah-b-pazi» = true) ∧
    ((l ∧ ¬ allowed «rebbi-jeremiah-b-hanina» l d) ↔ l ∧ d) := by
  refine ⟨by decide, ?_⟩
  simp [allowed]
  grind

end Talmud.InsulationObjections
