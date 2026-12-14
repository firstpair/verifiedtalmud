import VerifiedTalmud.Catalog
/-! 3:3:6–7. Rebbi Phineas compares the dispute to this one. Rebbi Eliezer sprinkles four times, lest one diminish; Rebbi Joshua once, lest one add. The flags say each violation is passive. Rebbi Joshua holds it is better to transgress passively, by not doing, than by an act one performs. -/
namespace Talmud.AddingOrDiminishingTheBlood
open Catalog

def paragraph6 : List String := ["[אָמַר", "רִבִּי", "פִינְחָס.", "אַתְיָין", "אִילֵּין", "פְּלוּגָתָא", "כְאִילֵּין", "פְּלֻגְוָותָא."]
def paragraph7 : List String := ["דְּתַּנִּינָן", "תַּמָּן.", "הַנִּיתָּנִין", "בְּמַתָּנָה", "אַחַת", "וכו׳.", "אָמַר", "לוֹ", "רִבִּי", "אֱלִיעֶזֶר.", "וְלֹא", "נִמְצֵאתָ", "עוֹבֵר", "עַל", "בַּל", "תִּגְרַע.", "אָמַר", "לוֹ", "רַבִּי", "יְהוֹשֻׁעַ.", "וְלֹא", "נִמְצֵאתָ", "עוֹבֵר", "עַל", "בַּל", "תּוֹסִף.", "אָמַר", "לוֹ.", "מוּטָב", "לַעֲבוֹר", "עַל", "מִצְוָה", "בְלֹא", "תַעֲשֶׂה", "שֶׁלֹּא", "בָאָת", "לְפָנַי", "מִמִּצְוָה", "בְלֹא", "תַעֲשֶׂה", "שֶׁבָּאָת", "לְפָנַי.]"]

def words : List String := paragraph6 ++ paragraph7
abbrev sprinklings (eliezerView : Bool) : Nat := if eliezerView then 4 else 1
abbrev better (passiveA passiveB : Bool) : Bool := passiveA && !passiveB

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 1).take 2 = ["רִבִּי", "פִינְחָס."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 4 = ["אָמַר", "לוֹ", "רִבִּי", "אֱלִיעֶזֶר."]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 24).take 4 = ["אָמַר", "לוֹ", "רַבִּי", "יְהוֹשֻׁעַ."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 18).take 6 = ["וְלֹא", "נִמְצֵאתָ", "עוֹבֵר", "עַל", "בַּל", "תִּגְרַע."]) ∧
    (sprinklings true = 4 ∧ sprinklings false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 36).take 9 = ["מוּטָב", "לַעֲבוֹר", "עַל", "מִצְוָה", "בְלֹא", "תַעֲשֶׂה", "שֶׁלֹּא", "בָאָת", "לְפָנַי"]) ∧
    (better true false = true ∧ better false true = false ∧ better true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AddingOrDiminishingTheBlood
