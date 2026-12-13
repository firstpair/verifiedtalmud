import VerifiedTalmud.Catalog
/-! 2:1:5. Compare two stated grounds for treating produce as demai, a majority from Israelite suppliers and purchases from both sources. With two sources, the second condition alone holds exactly when the Israelite share is positive but no larger than the other. For a fixed total and two sources both grounds apply exactly above half and below the full total. This compares the cited conditions without treating either as an exhaustive ruling. -/
namespace Talmud.YohananAndTheMixedSourcesOfProduce
open Catalog

def words : List String := ["מַתְנִיתָא", "מְסַיְיעָא", "לְדֵין", "וּמַתְנִיתָא", "מְסַיְיעָא", "לְדֵין.", "מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "לָעְזָר.", "הַתַּגָּר", "בְּכָל", "מָקוֹם", "דְּמַאי.", "אֵימָתַי", "בִּזְמַן", "שֶׁרוֹב", "מִכְנָסוֹ", "מִיִּשְׂרָאֵל", "אֲבָל", "אִם", "הָיָה", "לוֹקֵח", "מִן", "הַגּוֹי", "וַודַּאי.", "מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן.", "תַּנִּי", "רִבִּי", "נְחֶמְיָה", "אָמַר", "אֶחָד", "גּוֹי", "וְאֶחָד", "יִשְׂרָאֵל", "כּוּתִי", "וְאֶחָד", "עַם", "הָאָרֶץ", "פְּעָמִים", "שֶׁהוּא", "לוֹקֵח", "פַּעַם", "אַחַת", "מִן", "הַגּוֹי", "פַּעַם", "אַחַת", "מִיִּשְׂרָאֵל", "דְּמַאי."]

def majority (a b : Nat) := b < a
def varied (a b : Nat) := 0 < a ∧ 0 < b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 2 = ["לְרִבִּי", "לָעְזָר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 2 = ["לְרִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 31).take 2 = ["רִבִּי", "נְחֶמְיָה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 15).take 4 = ["בִּזְמַן", "שֶׁרוֹב", "מִכְנָסוֹ", "מִיִּשְׂרָאֵל"] ∧
     (words.drop 45).take 8 = ["פַּעַם", "אַחַת", "מִן", "הַגּוֹי", "פַּעַם", "אַחַת", "מִיִּשְׂרָאֵל", "דְּמַאי."]) ∧
    ((varied a b ∧ ¬ majority a b) ↔ 0 < a ∧ a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold varied majority
  omega

theorem consequence (a b t : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 6).take 4 = ["מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "לָעְזָר."] ∧
     (words.drop 26).take 4 = ["מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן."] ∧
     (words.drop 30).take 3 = ["תַּנִּי", "רִבִּי", "נְחֶמְיָה"]) ∧
    (a + b = t → ((varied a b ∧ majority a b) ↔ t < 2*a ∧ a < t)) := by
  refine ⟨by decide, ?_⟩
  unfold varied majority
  omega

end Talmud.YohananAndTheMixedSourcesOfProduce
