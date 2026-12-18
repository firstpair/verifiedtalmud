import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MourningHandover
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:5:9.
MODELING: Separate the Sabbath bundle of concessions from the meal concession on handover. Use the broader bundle, not a single permission, in the inference endorsed by Joshua ben Levi. -/

def cases (sabbath : Prop) (publicCare : Prop) (meals : Prop) (allEase : Prop) := (sabbath → allEase) ∧ (allEase ∨ publicCare → meals)

def reason (p : Person) (allEase : Prop) (duties : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (allEase → duties)

def attribution9 : List String := ["אָבֵל", "כָּל", "זְמַן", "שֶׁמֵּתוֹ", "מוּטַּל", "לְפָנָיו", "אוֹכֵל", "אֶצֶל", "חֲבֵירוֹ.", "אֵין", "לוֹ", "חֶבֵר", "אוֹכֵל", "בְּבַיִת", "אַחֵר.", "אֵין", "לוֹ", "בַיִת", "אַחֵר", "עוֹשֶׂה", "מְחִיצָה", "וְאוֹכֵל.", "אִם", "אֵינוֹ", "יָכוֹל", "לַעֲשׂוֹת", "מְחִיצָה", "הוֹפֵך", "אֶת", "פָּנָיו", "כְּנֶגֶד", "הַכּוֹתֶל", "וְאוֹכֵל.", "וְאֵינוֹ", "לֹא", "מֵיסַב", "וְאוֹכֵל.", "וְלֹא", "אוֹכֵל", "כָּל", "צוֹרְכוֹ.", "וְלֹא", "שׁוֹתֶה", "כָל", "צוֹרְכוֹ.", "וְלֹא", "אוֹכֵל", "בָּשָׂר", "וְלֹא", "שׁוֹתֶה", "יַיִן.", "וְאֵין", "מְזַמְּנִין", "עָלָיו.", "וְאִם", "בֵּירַךְ", "אֵין", "עוֹנִין", "אַחֲרָיו", "אָמֵן.", "וַאֲחֵרִים", "שֶׁבֵּירְכוּ", "אֵינוֹ", "עוֹנֶה", "אַחֲרֵיהֶן", "אָמֵן.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים.", "בַּחוֹל.", "אֲבָל", "בַּשַּׁבָּת", "מֵיסַב", "וְאוֹכֵל.", "וְאוֹכֵל", "כָּל", "צוֹרְכוֹ.", "וְשׁוֹתֶה", "כָל", "צוֹרְכוֹ.", "וְאוֹכֵל", "בָּשָׂר", "וְשׁוֹתֶה", "יַיִן.", "וּמְזַמְּנִין", "עָלָיו.", "וְאִם", "בֵּירַךְ", "עוֹנִין", "אַחֲרָיו", "אָמֵן.", "וַאֲחֵרִים", "שֶׁבֵּירְכוּ", "עוֹנֶה", "אַחֲרֵיהֶן", "אָמֵן.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "הוֹאִיל", "וְהִיתַּרְתָּה", "לוֹ", "אֶת", "כָּל", "אֵילּוּ", "חַיְּיבֵיהוּ", "בִּשְׁאַר", "מִצְוֹתֶיהָ", "שֶׁלְתּוֹרָה.", "חַיֵּי", "שָׁעָה", "הִיתַּרְתָּה", "לוֹ", "חַיֵּי", "עוֹלָם", "לֹא", "כָל", "שֶׁכֵּן.", "רִבִּי", "יּודָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הֲלָכָה", "כְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "נִמְסַר", "לָרַבִּים", "אוֹכֵל", "בָּשָׂר", "וְשׁוֹתֶה", "יַיִן.", "נִמְסַר", "לַכַּתָּפִים", "כְּמִי", "שֶׁנִּמְסַר", "לָרַבִּים."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution9.drop 120).take 4 = ["רִבִּי", "יּודָה", "בַּר", "פָּזִי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution9.drop 125).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem sabbathExtension (sabbath : Prop) (publicCare : Prop) (meals : Prop) (allEase : Prop) (duties : Prop) : (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (cases sabbath publicCare meals allEase → reason «rabban-shimon-b-gamliel-(ii)» allEase duties → sabbath → meals ∧ duties) := by
  refine ⟨by decide, ?_⟩
  unfold cases reason at *
  grind

theorem handoverInsufficient  : (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (cases False True True False ∧ reason «rabban-shimon-b-gamliel-(ii)» False True ∧ reason «rabban-shimon-b-gamliel-(ii)» False False) := by
  refine ⟨by decide, ?_⟩
  unfold cases reason at *
  grind

end Talmud.MourningHandover
