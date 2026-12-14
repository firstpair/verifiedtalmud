import VerifiedTalmud.Catalog
/-! 7:1:3. The first flag marks produce on which a proviso was made before the Sabbath, as the mishna describes, the second that the fixing is done on the Sabbath. On a weekday fixing needs no proviso. “All the days” includes the Sabbath, so produce with a proviso may be fixed then. That without a proviso it may not is the modeling assumption the question implies. -/
namespace Talmud.FixingTithesOnTheSabbath
open Catalog

def words : List String := ["רִבִּי", "יַנַּאי", "הֲוָה", "לֵיהּ", "תְּנַאי", "וַדַּאי", "שְׁאַל", "לְרִבִּי", "חִיָיא", "רוּבָּה", "מַהוּ", "מְתַקְּנָהּ", "בְּשׁוּבְתָא.", "אָמַר", "לֵיהּ", "לְמַעַן", "תִּלְמַד", "לְיִרְאָה", "אֶת", "יי", "אֱלֹהֶיךָ", "כָּל", "הַיָּמִים", "וַאֲפִילוּ", "בְשַׁבָּת.", "מַהוּ", "דְחָמַת", "מֵיקַל", "בַּלָּשִׁי", "תָלוּי", "בִּי.", "אָמַר", "לֵיהּ", "עָתִיד", "אַתְּ", "לְהַנְהִיג", "שְׂרָרָה", "עַל", "יִשְׂרָאֵל."]

abbrev mayFix (stipulated sabbath : Bool) : Bool := !sabbath || stipulated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 0).take 4 = ["רִבִּי", "יַנַּאי", "הֲוָה", "לֵיהּ"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 6).take 4 = ["שְׁאַל", "לְרִבִּי", "חִיָיא", "רוּבָּה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 6 = ["רִבִּי", "יַנַּאי", "הֲוָה", "לֵיהּ", "תְּנַאי", "וַדַּאי"]) ∧
    (mayFix s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 17).take 7 = ["לְיִרְאָה", "אֶת", "יי", "אֱלֹהֶיךָ", "כָּל", "הַיָּמִים", "וַאֲפִילוּ"]) ∧
    (mayFix true t = true ∧ mayFix false true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FixingTithesOnTheSabbath
