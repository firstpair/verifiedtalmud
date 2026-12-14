import VerifiedTalmud.Catalog
/-! 1:6:5–6. A true first flag marks repentance and a true second flag a positive commandment. Rabbi Zeira’s condition is applied to prohibitions. A true flag marks a sin of thought alone. -/
namespace Talmud.OlahAtonesForThought
open Catalog

def paragraph5 : List String := ["עֲשֵׂה", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "עָשָׂה", "תְשׁוּבָה.", "לֹא", "תַעֲשֶׂה.", "רִבִּי", "שְׁמוּאֵל", "בְשֵׁם", "רִבִּי", "זֵירָא.", "וְהוּא", "שֶׁעָשָׂה", "תְשׁוּבָה.", "הָאוֹמֵר.", "אֵין", "הָעוֹלָה", "מְכַפֶּרֶת", "אֵין", "הָעוֹלָה", "מְכַפֶּרֶת.", "מְכַפֶּרֶת", "הִיא", "עַל", "כּוֹרְחוֹ.", "הָאוֹמֵר.", "אֵין", "יוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר", "אֵין", "יוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר.", "מְכַפֵּר", "הוּא", "לוֹ", "עַל", "כּוֹרְחוֹ.", "אֵי", "אֶיפְשִׁי", "שֶׁיְּכַפֵּר", "לִי.", "אֵין", "מְכַפֵּר", "לוֹ", "עַל", "כָּרְחוֹ.", "אָמַר", "רִבִּי", "חֲנִינָה", "בֵּירִבִּי", "הִלֵּל.", "לָא", "מִסְתַּבְּרָא", "דְאֶילָּא", "חִילוּפִין.", "לָא", "כוֹלָא", "מִן", "בַּר", "נַשָּׂא", "מֵימַר", "לְמַלְכָּא.", "דְּלֵית", "אַתְּ", "מְלִיךְ."]
def paragraph6 : List String := ["הָעוֹלָה", "מְכַפֶּרֶת", "עַל", "הִירְהוּר", "הַלֵּב.", "מַאי", "טַעֲמָא.", "וְהָעוֹלָה", "עַל", "רוּחֲכֶם", "הָיֹה", "לֹא", "תִהְיֶה.", "אָמַר", "רִבִּי", "לֵוִי.", "הָעוֹלָה", "מְכַפֶּרֶת", "עַל", "רוּחֲכֶם.", "וְכֵן", "אִיּוֹב", "הוּא", "אוֹמֵר.", "אוּלַי", "חָטְאוּ", "בָנַיי", "וּבֵרְכוּ", "אֱלֹהִים", "בִּלְבָבָם.", "הָדָא", "אָמְרָה", "שֶׁעוֹלָה", "מְכַפֶּרֶת", "עַל", "הִירְהוּר", "הַלֵּב."]

def words : List String := paragraph5 ++ paragraph6
abbrev atones (willing : Bool) (positive : Bool) := positive || willing
abbrev olahCovers (thought : Bool) := thought

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 13).take 1 = ["זֵירָא."]) else
  if p = «rabbi-levi» then decide ((words.drop 85).take 1 = ["לֵוִי."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 14).take 3 = ["וְהוּא", "שֶׁעָשָׂה", "תְשׁוּבָה."]) ∧
    (atones false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 70).take 5 = ["הָעוֹלָה", "מְכַפֶּרֶת", "עַל", "הִירְהוּר", "הַלֵּב."]) ∧
    (olahCovers t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OlahAtonesForThought
