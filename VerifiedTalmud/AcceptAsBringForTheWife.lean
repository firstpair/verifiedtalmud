import VerifiedTalmud.Catalog
/-! 6:1:1–2. The first flag says the wife appointed the agent; the second that she said accept; the third takes the view of Rabban Shimon ben Gamliel, who holds the same even when she said take. The husband’s agent may always retract. One may obtain for a person in her absence only what benefits her, and a divorce is to her detriment. Rebbi Shammai objects that she may have been crying out for a divorce; she may have changed her mind. -/
namespace Talmud.AcceptAsBringForTheWife
open Catalog

def paragraph1 : List String := ["משנה:", "הָאוֹמֶר", "הִתְקַבֵּל", "גֵּט", "זֶה", "לְאִשְׁתִּי", "אוֹ", "הוֹלֵךְ", "גֵּט", "זֶה", "לְאִשְׁתִּי", "אִם", "רָצָה", "לְהַחֲזִיר", "יַחֲזִיר.", "הָאִשָּׁה", "שֶׁאָמְרָה", "הִתְקַבֵּל", "לִי", "גִּיטִּי", "אִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר.", "לְפִיכָךְ", "אִם", "אָמַר", "לוֹ", "הַבַּעַל", "אֵי", "אֶיפְשִׁי", "שֶׁתְּקַבֵּל", "לָהּ", "אֶלָּא", "הוֹלֵךְ", "וְתֵן", "לָהּ", "אִם", "רָצָה", "לְהַחֲזִיר", "יַחֲזִיר.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "אַף", "הָאוֹמֶרֶת", "טוֹל", "לִי", "גִּיטִּי", "אִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר."]
def paragraph2 : List String := ["הלכה:", "הָאוֹמֶר", "הִתְקַבֵּל", "גֵּט", "זֶה", "לְאִשְׁתִּי", "כול׳.", "בְּכָל", "אָתָר", "אַתְּ", "אָמַר.", "הִתְקַבֵּל", "כִּזְכֵה.", "הָכָא", "אַתְּ", "אָמַר.", "הִתְקַבֵּל", "כְּהוֹלִךְ.", "שַׁנְיָיה", "הִיא", "שֶׁזָּכִין", "לוֹ", "לְאָדָם", "שֶׁלֹּא", "בְּפָנָיו.", "הָתִיב", "רִבִּי", "שַׁמַּי.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיְתָה", "צוֹוַחַת", "לְהִתְגָּרֵשׁ.", "אֲנִי", "אוֹמֵר.", "שֶׁמָּא", "חָזְרָה", "בָהּ.", "הָא", "תַנִּינָן.", "הִיא", "עַצְמָהּ", "מֵבִיאָה", "אֶת", "גִּיטָּהּ.", "חָשׁ", "לוֹמַר", "שֶׁמָּא", "חָזְרָה", "בָהּ.", "תַּמָּן", "הִיא", "חָבָה", "לְעַצְמָהּ.", "בְּרַם", "הָכָא", "חוֹב", "לָהּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayRetract (appointedByWife acceptWording rsbgView : Bool) := !(appointedByWife && (acceptWording || rsbgView))
abbrev actsAsObtain (benefitToHer sheAppointed : Bool) := benefitToHer || sheAppointed

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 42).take 5 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר"]) else
  if p = «rebbi-shammai» then decide ((words.drop 82).take 3 = ["הָתִיב", "רִבִּי", "שַׁמַּי."]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rebbi-shammai» = true ∧
     (words.drop 15).take 10 = ["הָאִשָּׁה", "שֶׁאָמְרָה", "הִתְקַבֵּל", "לִי", "גִּיטִּי", "אִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר."]) ∧
    (mayRetract false a r = true ∧ mayRetract true true r = false ∧ mayRetract true false r = !r) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rebbi-shammai» = true ∧
     (words.drop 70).take 5 = ["הָכָא", "אַתְּ", "אָמַר.", "הִתְקַבֵּל", "כְּהוֹלִךְ."]) ∧
    (actsAsObtain false false = false ∧ actsAsObtain b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AcceptAsBringForTheWife
