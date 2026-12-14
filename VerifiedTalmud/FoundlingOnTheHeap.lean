import VerifiedTalmud.Catalog
/-! 1:10:6. The flags record a ruling that she is unfit and that the case is the same as his father’s. The same flags. An amora named Rabbi Yose answers that the exposed child is another case, since it is the unfit who cast a child away; he is not linked. -/
namespace Talmud.FoundlingOnTheHeap
open Catalog

def words : List String := ["מַעֲשֶׂה", "בְתִינוֹקֶת", "שֶׁרָאוּ", "אוֹתָהּ", "מוּשְׁלֶכֶת", "לְאִישְׁפָּה.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "וְאָמַר.", "תִּיטָּפֵל", "לְעִיסָּה.", "רִבִּי", "יִרְמְיָה", "סָבַר", "מֵימַר.", "לְעִיסָּה", "כְשֵׁירָה.", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "חָלוּק", "עַל", "אָבִיו.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וַאֲפִילוּ", "תֵימָא.", "לְעִיסָּה", "פְסוּלָה.", "לֵית", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "חָלוּק", "עַל", "אָבִיו.", "לָמָּה.", "כְּשֵׁירִים", "מְזַנִּין", "וּפְסוּלִין", "מַשְׁלִיכִין."]

abbrev differsFromFather (ruledUnfit sameCase : Bool) := ruledUnfit && sameCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 9).take 4 = ["רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 16).take 3 = ["רִבִּי", "יִרְמְיָה", "סָבַר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 20).take 2 = ["לְעִיסָּה", "כְשֵׁירָה."]) ∧
    (differsFromFather false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 45).take 4 = ["כְּשֵׁירִים", "מְזַנִּין", "וּפְסוּלִין", "מַשְׁלִיכִין."]) ∧
    (differsFromFather true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FoundlingOnTheHeap
