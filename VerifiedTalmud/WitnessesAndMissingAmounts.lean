import VerifiedTalmud.Catalog
/-! 10:2:1. Assume every signature is otherwise valid and treat the stated numbers as minima. Value one sela at four zuz and a maneh at one hundred. The two examples straddle the point where the amounts agree. The floor is two of the specified unit. Ben Azzai and Rabbi Akiva are named without assigning either opinion to a particular speaker. In their example, a claim of five leaves three over the minimum for the oath dispute. -/
namespace Talmud.WitnessesAndMissingAmounts
open Catalog

def words : List String := ["משנה:", "גֵּט", "פָּשׁוּט", "עֵדָיו", "שְׁנַיִם", "וּמְקוּשָּׁר", "עֵדָיו", "שְׁלֹשָׁה.", "פָּשׁוּט", "שֶׁכָּתַב", "בּוֹ", "עֵד", "אֶחָד", "וּמְקוּשָּׁר", "שֶׁכָּתוּב", "בּוֹ", "שְׁנַיִם", "שְׁנֵיהֶן", "פְּסוּלִין.", "כָּתוּב", "בּוֹ", "זוּזִין", "מְאָה", "דִי", "הִימּוֹ", "סִלְעִין", "עֶשְׂרִין", "אֵין", "לוֹ", "אֶלֶּא", "עֶשְׂרִים.", "זוּזִין", "מְאָה", "דִי", "הִימּוֹ", "סִלְעִין", "תְּלָתִין", "אֵין", "לוֹ", "אֶלָּא", "מְנָה.", "כְּסַף", "זוּזִין", "דִּי", "אִינּוּן", "וְנִמְחַק", "אֵין", "פָּחוּת", "מִשְּׁנַיִם.", "כְּסַף", "סִלְעִין", "דִּי", "אִינּוּן", "וְנִמְחֲקוּ", "אֵין", "פָּחוּת", "מִשְּׁנַיִם.", "דַּרְכּוֹנוֹת", "דִּי", "אִינּוּן", "וְנִמְחַק", "אֵין", "פָּחוּת", "מִשְּׁנַיִם."]
def context10s2p2 : List String := ["הלכה:", "גֵּט", "פָּשׁוּט", "עֵדָיו", "שְׁנַיִם", "כול׳.", "תַּנֵּי.", "זוּזִין", "דִּינוּן", "וְנִמְחֲקוּ.", "חֲמִשָּׁה.", "וַהֲלָהּ", "אוֹמֵר.", "אֵינוֹ", "אֶלָּא", "שְׁנַיִם.", "תַּמָּן", "אָמְרֵי.", "בֶּן", "עַזַּאי", "וְרִבִּי", "עֲקִיבָה.", "חַד", "אָמַר.", "נוֹתֵן", "שְׁנַיִם", "וְנִשְׁבַּע", "עַל", "הַשְּׁאָר.", "וְחַד", "אָמַר.", "כֵּיוָן", "שֶׁאִילּוּ", "לֹא", "הוֹדָה", "לוֹ", "כָּל", "עִיקָּר", "לֹא", "הָיָה", "לוֹ", "אֶלָּא", "שְׁנַיִם", "אֵינוֹ", "נִשְׁבַּע", "אֶלָּא", "עַל", "מַה", "שֶׁהוֹדָה."]


def signatures (folded : Bool) (count : Nat) := (if folded then 3 else 2) ≤ count
def lowerAmount (zuz sela : Nat) := min zuz (4 * sela)
def excess (claimed : Nat) := claimed - 2

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((context10s2p2.drop 18).take 2 = ["בֶּן", "עַזַּאי"]) else
  if p = «rabbi-akiva» then decide ((context10s2p2.drop 20).take 2 = ["וְרִבִּי", "עֲקִיבָה."]) else
  false

theorem foldedDeed (n : Nat) :
    ((words.drop 1).take 7 = ["גֵּט", "פָּשׁוּט", "עֵדָיו", "שְׁנַיִם", "וּמְקוּשָּׁר", "עֵדָיו", "שְׁלֹשָׁה."] ∧
     (words.drop 17).take 2 = ["שְׁנֵיהֶן", "פְּסוּלִין."]) ∧
    ((signatures false n ∧ ¬ signatures true n) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  simp [signatures] <;> omega

theorem conflictingAmounts (s : Nat) :
    ((words.drop 21).take 10 = ["זוּזִין", "מְאָה", "דִי", "הִימּוֹ", "סִלְעִין", "עֶשְׂרִין", "אֵין", "לוֹ", "אֶלֶּא", "עֶשְׂרִים."] ∧
     (words.drop 31).take 10 = ["זוּזִין", "מְאָה", "דִי", "הִימּוֹ", "סִלְעִין", "תְּלָתִין", "אֵין", "לוֹ", "אֶלָּא", "מְנָה."]) ∧
    ((lowerAmount 100 s = 100 ↔ 25 ≤ s) ∧ lowerAmount 100 20 = 80 ∧ lowerAmount 100 30 = 100) := by
  refine ⟨by decide, ?_⟩
  unfold lowerAmount
  omega

theorem erasedNumeral (n : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context10s2p2.drop 22).take 7 = ["חַד", "אָמַר.", "נוֹתֵן", "שְׁנַיִם", "וְנִשְׁבַּע", "עַל", "הַשְּׁאָר."] ∧
     (words.drop 41).take 8 = ["כְּסַף", "זוּזִין", "דִּי", "אִינּוּן", "וְנִמְחַק", "אֵין", "פָּחוּת", "מִשְּׁנַיִם."] ∧
     (words.drop 57).take 7 = ["דַּרְכּוֹנוֹת", "דִּי", "אִינּוּן", "וְנִמְחַק", "אֵין", "פָּחוּת", "מִשְּׁנַיִם."]) ∧
    (2 ≤ n → 2 + excess n = n ∧ excess 5 = 3 ∧ (excess n = 0 ↔ n = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold excess
  omega

end Talmud.WitnessesAndMissingAmounts
