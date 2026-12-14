import VerifiedTalmud.Catalog
/-! 4:2:4–5. The flags choose the first view, mark a vow on his property only, and mark that no one else can heal him. The text reads רבי יודה; he is taken as the Amora Rebbi Yudan, as the English has it, and Rebbi Yose as Rebbi Yose bar Zevida, by convention. When there is no one else to heal him, whatever the vow; not every healer succeeds. -/
namespace Talmud.HealingTheOneUnderAVow
open Catalog

def paragraph4 : List String := ["תַּמָּן", "תַּנִּינָן.", "מְרַפְּאֵהוּ", "רְפוּאַת", "נֶפֶשׁ", "אֲבָל", "לֹא", "רְפוּאַת", "מָמוֹן.", "רִבִּי", "יוּדָה", "וְרִבִּי", "יוֹסֵי.", "חַד", "אָמַר.", "כָּאן", "בִּמְדִירָה", "מִגּוּפוֹ", "וְכָאן", "בִּמְדִירָה", "מִנְכָסָיו.", "וְחָרָנָה", "אָמַר.", "כָּאן", "בְּשֶׁיֵּשׁ", "לוֹ", "מִי", "שֶׁיְרַפְּאֶנּוּ", "וְכָאן", "בְּשֶׁאֵין", "לוֹ", "מִי", "שֶׁיְרַפְּאֶנּוּ.", "אִם", "בְּשֶׁיֵּשׁ", "לוֹ", "מִי", "שֶׁיְרַפְּאֶנּוּ", "אֲפִילוּ", "רְפוּאַת", "נֶפֶשׁ", "לֹא", "יְרַפְּאֶנּוּ.", "לֹא", "מִכָּל", "אָדָם", "זוֹכֶה", "לְהִתְרַפּוֹת."]
def paragraph5 : List String := ["וְלֹא", "נִיכְסֵי", "הַמַּחֲזִיר", "הֵן", "שֶׁהֵן", "אֲסוּרִין", "לְבַעַל", "הַפָּרָה.", "עוּלָּא", "בַּר", "יִשְׁמָעֵאל", "בְּשֵׁם", "רִבִּי", "יִצְחָק.", "כְּשֶׁהָיוּ", "נִיכְסֵי", "זֶה", "אֲסוּרִין", "עַל", "זֶה", "וְנִיכְסֵי", "זֶה", "אֲסוּרִין", "עַל", "זֶה."]

def words : List String := paragraph4 ++ paragraph5
abbrev mayHeal (firstView vowOnPropertyOnly noOtherHealer : Bool) := if firstView then vowOnPropertyOnly else noOtherHealer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 9).take 3 = ["רִבִּי", "יוּדָה", "וְרִבִּי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 11).take 2 = ["וְרִבִּי", "יוֹסֵי."]) else
  if p = «ulla-bar-yishmael» then decide ((words.drop 56).take 4 = ["עוּלָּא", "בַּר", "יִשְׁמָעֵאל", "בְּשֵׁם"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «ulla-bar-yishmael» = true ∧
     (words.drop 2).take 6 = ["מְרַפְּאֵהוּ", "רְפוּאַת", "נֶפֶשׁ", "אֲבָל", "לֹא", "רְפוּאַת"]) ∧
    (mayHeal true true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «ulla-bar-yishmael» = true ∧
     (words.drop 43).take 4 = ["לֹא", "מִכָּל", "אָדָם", "זוֹכֶה"]) ∧
    (mayHeal false p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HealingTheOneUnderAVow
