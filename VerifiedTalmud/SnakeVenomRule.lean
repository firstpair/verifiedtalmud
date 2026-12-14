import VerifiedTalmud.Catalog
/-! 2:3:10–11. A true flag marks snake venom. Other venoms are said to cause sores. The story concerns a jug left uncovered. The comparison uses only the kind of venom. -/
namespace Talmud.SnakeVenomRule
open Catalog

def paragraph10 : List String := ["חַד", "בַּר", "נַשׁ", "הֲוָה", "לֵיהּ", "חַד", "גְּרַב", "מֻגְלֵי", "בָּעֲרוּבַת", "צוֹמָא", "רַבָּא.", "אֲזַל", "בָעֵי", "לְמִישְׁפְּכֵיהּ.", "אֲמַר", "לֵיהּ", "חַבְרֵיהּ.", "אַיְיתִי", "וַאֲנָא", "שָׁתֵי", "לֵיהּ.", "אֲמַר", "לֵיהּ.", "מֻגְלֵי", "הֲוָה.", "אֲמַר", "לֵיהּ.", "מָרֵיהּ", "דְּיוֹמָא", "קָאִים.", "לָא", "אִסְפַּק", "מִיטְעַם", "עַד", "דְּאִיתְחַלְחַל."]
def paragraph11 : List String := ["רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "כָּל", "אִירְסִים", "מַעֲלִין", "חַטָּטִין", "וְשֶׁלָּנָחָשׁ", "מֵמִית.", "רִבִּי", "חִיָיה", "אָמַר.", "אֵין", "נִשְׁאָלִין", "עַל", "הַגִּילּוּיִם.", "רִבִּי", "יִרְמְיָה", "בְעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "מָרֵיהּ", "דִּשְׁמוּעֲתָא", "אִישְׁאִיל", "לֵיהּ."]

def words : List String := paragraph10 ++ paragraph11
abbrev fatal (snake : Bool) := snake

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 36).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 39).take 3 = ["חִיָיה", "בַּר", "בָּא."]) else
  if p = «rav-zera» then decide ((words.drop 60).take 1 = ["זְעִירָא."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 42).take 6 = ["כָּל", "אִירְסִים", "מַעֲלִין", "חַטָּטִין", "וְשֶׁלָּנָחָשׁ", "מֵמִית."]) ∧
    (fatal s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 23).take 2 = ["מֻגְלֵי", "הֲוָה."]) ∧
    (fatal a ≠ fatal b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SnakeVenomRule
