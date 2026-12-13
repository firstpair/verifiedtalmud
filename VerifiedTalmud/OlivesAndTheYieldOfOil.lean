import VerifiedTalmud.Catalog
/-! 1:2:2. To illustrate the concern about loss to the priests, suppose the raw measure equals the intended oil measure. Every unit lost in processing then becomes one unit of shortfall. For a positive target, avoiding a shortfall in this model requires at least the target plus the processing loss. Compensating once need not ensure future compensation. -/
namespace Talmud.OlivesAndTheYieldOfOil
open Catalog

def words : List String := ["הלכה:", "תַּמָּן", "תַּנִּינָן", "אֵין", "תּוֹרְמִין", "מִדָּבָר", "שֶׁנִּגְמְרָה", "מְלַאכְתּוֹ", "עַל", "דָּבָר", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתּוֹ", "וָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מִפְּנֵי", "גֶזֶל", "הַשֵּׁבֶט.", "מָהוּ", "מִפְּנֵי", "גֶזֶל", "הַשֵּׁבֶט.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "מִפְּנֵי", "הַטּוֹרַח.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיְתָה", "שְׂעוֹרָה", "שֶׁל", "אוֹרֶז", "נַחַת", "רוּחַ", "הוּא", "לְאָדָם", "לִהְיוֹת", "כּוֹתֵשׁ", "כָּל", "שֶׁהוּא.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיְתָה", "שִׁבֳּלִים.", "עַד", "כָּאן", "קַשֵׁי.", "רִבִּי", "חֲנִינָא", "רִבִּי", "מָנָא", "לֹא", "אָמַר", "כֵּן", "אֶלָּא", "שֶׁהוּא", "מְבַקֵּשׁ", "לִתְרוֹם", "לְפִי", "שֶׁמֶן", "וְאֵינוֹ", "תוֹרֵם", "אֶלָּא", "לְפִי", "זֵתִים.", "הַגַּע", "עַצְמָךְ", "שֶׁתָּרַם", "לְפִי", "שֶׁמֶן.", "כְּדוֹן", "עֲבַד", "כֵּן", "זְמָן", "חוֹרָן", "לָא", "עֲבַד", "כֵּן.", "וְלֹא", "עוֹד", "אֶלָּא", "דְחַבְרֵיהּ", "חָמִי", "לֵיהּ", "וְאוֹמֵר", "זֶה", "מִתְכַּוֵין", "לְרַבּוֹת", "וַאֲנִי", "אֵינִי", "מִתְכַּוֵין", "לְרַבּוֹת."]

def delivered (fruit waste : Nat) := fruit - waste
def shortage (goal fruit waste : Nat) := goal - delivered fruit waste

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 57).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem textualCase (w n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 22).take 3 = ["מִפְּנֵי", "גֶזֶל", "הַשֵּׁבֶט."] ∧
     (words.drop 63).take 10 = ["שֶׁהוּא", "מְבַקֵּשׁ", "לִתְרוֹם", "לְפִי", "שֶׁמֶן", "וְאֵינוֹ", "תוֹרֵם", "אֶלָּא", "לְפִי", "זֵתִים."]) ∧
    (w ≤ n → shortage n n w = w) := by
  refine ⟨by decide, ?_⟩
  unfold shortage delivered
  omega

theorem consequence (n f w : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 73).take 5 = ["הַגַּע", "עַצְמָךְ", "שֶׁתָּרַם", "לְפִי", "שֶׁמֶן."] ∧
     (words.drop 78).take 8 = ["כְּדוֹן", "עֲבַד", "כֵּן", "זְמָן", "חוֹרָן", "לָא", "עֲבַד", "כֵּן."]) ∧
    (0 < n → (shortage n f w = 0 ↔ n + w ≤ f)) := by
  refine ⟨by decide, ?_⟩
  unfold shortage delivered
  omega

end Talmud.OlivesAndTheYieldOfOil
