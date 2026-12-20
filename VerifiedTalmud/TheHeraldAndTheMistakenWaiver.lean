import VerifiedTalmud.Catalog
/-! 6:2:1. Count only a defense that is upheld. Merely hearing the announcement or offering an unsuccessful argument is insufficient in this two-stage model. In the parallel animal case assume the purported abandonment was based on the testimony. Yoḥanan lets the first taker acquire. Ben Lakish treats the waiver as mistaken. This comparison concerns property only. -/
namespace Talmud.TheHeraldAndTheMistakenWaiver
open Catalog

def words : List String := ["משנה:", "אִם", "מָצְאוּ", "לוֹ", "זְכוּת", "פְּטָרוּהוּ", "וְאִם", "לָאו", "יוֹצֵא", "לִיסָּקֵל.", "וְהַכָּרוֹז", "יוֹצֵא", "לְפָנָיו", "אִישׁ", "פְּלוֹנִי", "בֶּן", "פְּלוֹנִי", "יוֹצֵא", "לִסָּקֵל", "עַל", "שֶׁעָבַר", "עֲבֵירָה", "פְלוֹנִית", "וּפְלוֹנִי", "וּפְלוֹנִי", "עֵדָיו", "וְכָל", "מִי", "שֶׁהוּא", "יוֹדֵעַ", "לוֹ", "זְכוּת", "יָבוֹא", "וִילַמֵּד:"]
def context6s2p2 : List String := ["הלכה:", "אִם", "מָצְאוּ", "לוֹ", "זְכוּת", "כול׳.", "תַּנֵּי.", "שׁוֹר", "הַיּוֹצֵא", "לִיסָּקֵל", "וְנִמְצְאוּ", "עֵידָיו", "זוֹמְמִין.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "כָּל", "הַקּוֹדֵם", "בּוֹ", "זָכָה.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "הֶפְקֵר", "טָעוּת", "הוּא.", "וְכֵן", "עֶבֶד", "הַיּוֹצֵא", "לִיסָּקֵל", "וְהִקְדִּישׁוֹ", "בְעָלָיו.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "זָכָה", "לְעַצְמוֹ.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "יֵיאוּשׁ", "שֶׁלְּטָעוּת", "הָיָה."]


def proceeds (initialDefense newDefense : Bool) := !initialDefense && !newDefense
def priorOwnerLoses (mistakenEffective led : Bool) := mistakenEffective && led

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context6s2p2.drop 13).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context6s2p2.drop 20).take 3 = ["רֵישׁ", "לָקִישׁ", "אָמַר."]) else
  false

theorem lastOpportunity (a b : Bool) :
    ((words.drop 1).take 9 = ["אִם", "מָצְאוּ", "לוֹ", "זְכוּת", "פְּטָרוּהוּ", "וְאִם", "לָאו", "יוֹצֵא", "לִיסָּקֵל."] ∧
     (words.drop 26).take 8 = ["וְכָל", "מִי", "שֶׁהוּא", "יוֹדֵעַ", "לוֹ", "זְכוּת", "יָבוֹא", "וִילַמֵּד:"]) ∧
    (proceeds a false ≠ proceeds a b ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem ownershipQuestion (led : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context6s2p2.drop 10).take 3 = ["וְנִמְצְאוּ", "עֵידָיו", "זוֹמְמִין."] ∧
     (context6s2p2.drop 23).take 3 = ["הֶפְקֵר", "טָעוּת", "הוּא."] ∧
     (words.drop 23).take 11 = ["וּפְלוֹנִי", "וּפְלוֹנִי", "עֵדָיו", "וְכָל", "מִי", "שֶׁהוּא", "יוֹדֵעַ", "לוֹ", "זְכוּת", "יָבוֹא", "וִילַמֵּד:"]) ∧
    (priorOwnerLoses true led ≠ priorOwnerLoses false led ↔ led = true) := by
  refine ⟨by decide, ?_⟩
  cases led <;> decide

end Talmud.TheHeraldAndTheMistakenWaiver
