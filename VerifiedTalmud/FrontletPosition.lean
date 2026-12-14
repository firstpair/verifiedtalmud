import VerifiedTalmud.Catalog
/-! 1:2:8. A true first flag selects the teaching that requires it to be on his forehead. The second flag records whether it is there. The first teaching supports Rabbi Yose son of Rabbi Bun and the second Rabbi Uqba. -/
namespace Talmud.FrontletPosition
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "הַצִּיץ", "מְרַצֶּה", "עַל", "מִצְחוֹ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֲפִילוּ", "בְזָוִיות.", "מָאן", "דְּאָמַר.", "הַצִּיץ", "מְרַצֶּה", "עַל", "מִצְחוֹ.", "וְהָיָה", "עַל", "מִצְחוֹ", "תָּמִיד.", "וּמָאן", "דְּאָמַר.", "אֲפִילוּ", "בְזָוִיות.", "מִן", "הָדָא", "דְיוֹם", "הַכִּיפּוּרִים.", "מָאן", "דְּאָמַר.", "הַצִּיץ", "מְרַצֶּה", "עַל", "מִצְחוֹ.", "מְסַיּיֵּעַ", "לְרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "מָאן", "דְּאָמַר.", "אֲפִילוּ", "בְזָוִיות.", "מְסַיּיֵּעַ", "לְרִבִּי", "עוּקְּבָּה."]

abbrev effects (strict onForehead : Bool) := !strict || onForehead

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 38).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rebbi-uqba» then decide ((words.drop 47).take 1 = ["עוּקְּבָּה."]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rebbi-uqba» = true ∧
     (words.drop 3).take 4 = ["הַצִּיץ", "מְרַצֶּה", "עַל", "מִצְחוֹ."] ∧
     (words.drop 10).take 2 = ["אֲפִילוּ", "בְזָוִיות."]) ∧
    (effects s f = false ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rebbi-uqba» = true ∧
     (words.drop 36).take 5 = ["מְסַיּיֵּעַ", "לְרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) ∧
    (effects a true = effects b true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FrontletPosition
