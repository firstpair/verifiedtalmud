import VerifiedTalmud.Catalog
/-! 4:5:1–2. A true flag marks produce that was consecrated at the moment the duty would have fallen. Value 1 is the smoothing of the pile and 2 is a third of growth. Bar Pedaya is linked to the entry Bar Padda. -/
namespace Talmud.TaughtTwiceForSmoothingAndThird
open Catalog

def paragraph1 : List String := ["משנה:", "הִקְדִּישׁ", "קָמָה", "וּפָדָה", "קָמָה", "חַיָיב.", "עֳמָרִין", "וּפָדָה", "עֳמָרִין", "חַיָיב.", "קָמָה", "וּפָדָה", "עֳמָרִין", "פְּטוּרָה", "שֶׁבִּשְׁעַת", "חוֹבָתָהּ", "הָיְתָה", "פְטוּרָה.", "וּכְיוֹצֵא", "בוֹ", "הַמַּקְדִּישׁ", "פֵּירוֹתָיו", "עַד", "שֶׁלֹּא", "בָאוּ", "לְעוֹנַת", "הַמַּעְשְׂרוֹת", "וּפְדָּאָן", "חַיָיבִין", "וּמִשֶׁבָּאוּ", "לְעוֹנַת", "הַמַּעְשְׂרוֹת", "וּפְדָּאָן", "חַיָיבִין.", "הִקְדִּישָׁן", "עַד", "שֶׁלֹּא", "נִגְמְרוּ", "וּגְמָרָן", "הַגִּזְבָּר", "וְאַחַר", "כָּךְ", "פְּדָאָן", "פְּטוּרִין", "שֶׁבִּשְעַת", "חוֹבָתָן", "הָיוּ", "פְטוּרִין."]
def paragraph2 : List String := ["הלכה:", "וְלָמָּה", "תַּנִּיתָהּ", "תְּרֵין", "זִימְנִין.", "רִבִּי", "יוֹנָה", "רִבִּי", "חִיָיא", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בְשֵׁם", "בַּר", "פְּדָיָה", "אַחַת", "לְמֵירוּחַ", "וְאַחַת", "לִשְׁלִישׁ.", "רִבִּי", "יוֹסֵי", "אָמַר", "רִבִּי", "בָּא", "וַחֲבֵרָיָא.", "חֲבֵרָיָא", "אָמְרֵי", "אַחַת", "לְמֵירוּחַ", "וְאַחַת", "לִשְׁלִישׁ.", "רִבִּי", "בָּא", "מְפָרֵשׁ", "בְּחַלָּה", "לְמֵירוּחַ.", "וּבְפֵיאָה", "בִשְׁלִישׁ."]

def words : List String := paragraph1 ++ paragraph2
abbrev liable (sacredAtDueTime : Bool) := !sacredAtDueTime
abbrev dueTime (hallah : Bool) : Nat := if hallah then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 53).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 58).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «bar-padda» then decide ((words.drop 62).take 2 = ["בַּר", "פְּדָיָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-padda» = true ∧
     (words.drop 10).take 8 = ["קָמָה", "וּפָדָה", "עֳמָרִין", "פְּטוּרָה", "שֶׁבִּשְׁעַת", "חוֹבָתָהּ", "הָיְתָה", "פְטוּרָה."]) ∧
    (liable s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-padda» = true ∧
     (words.drop 80).take 7 = ["רִבִּי", "בָּא", "מְפָרֵשׁ", "בְּחַלָּה", "לְמֵירוּחַ.", "וּבְפֵיאָה", "בִשְׁלִישׁ."]) ∧
    (dueTime true = 1 ∧ dueTime false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TaughtTwiceForSmoothingAndThird
