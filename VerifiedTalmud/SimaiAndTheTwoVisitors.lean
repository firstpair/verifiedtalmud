import VerifiedTalmud.Catalog
/-! 3:2:5. In an illustrative model of the two students, all other conditions are equal. Requiring preparation changes permission only when preparation is absent. The student’s conduct is distinguished from the rule on permission. Under the additional assumption that each visitor eats exactly when permitted, the ordered responses determine both positions and the absence of preparation. -/
namespace Talmud.SimaiAndTheTwoVisitors
open Catalog

def words : List String := ["חַד", "תַּלְמִיד", "מִן", "דְּרִבִּי", "סִימַיי", "אֲזַל", "לְאנטרדס.", "אַיְיתוֹן", "לֵיהּ", "דּוֹרְמַסְקִנָה", "וַאֲכַל.", "חַד", "תַּלְמִיד", "מִן", "דּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אֲזַל", "לְתַמָּן.", "אַיְיתוּ", "לֵיהּ", "דּוֹרְמַסְקִנָה", "וְלָא", "אֲכַל.", "אֲתַא", "וָמַר", "קוֹמֵי", "רַבֵּיהּ.", "אֲמַר.", "דּוּ", "נְהִג", "כְּשִׁיטַּת", "רַבֵּיהּ.", "דְּרִבִּי", "סִימַיי", "אֲמַר.", "אֵין", "הַגּוֹי", "צָרִיךְ", "הָכֵן.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "דַּמְדַּמְנִיּוֹת", "שֶׁבַּכֶּרֶם", "הֲרֵי", "אֵילּוּ", "אֲסוּרוֹת.", "רַב", "חוּנָה", "בְשֵׁם", "רַב.", "הַשֵּׁיצִים", "שֶׁבְּכֵפִיס", "הֲרֵי", "אֵילּוֹ", "מוּתָּרִין."]

def mayEat (requiresPrep ready : Bool) := !requiresPrep || ready

def inPassage (p : Person) : Bool :=
  if p = «rebbi-simai» then decide ((words.drop 3).take 2 = ["דְּרִבִּי", "סִימַיי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 14).take 4 = ["דּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 41).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rav» then decide ((words.drop 55).take 2 = ["בְשֵׁם", "רַב."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rebbi-simai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["אַיְיתוֹן", "לֵיהּ", "דּוֹרְמַסְקִנָה", "וַאֲכַל."] ∧
     (words.drop 20).take 5 = ["אַיְיתוּ", "לֵיהּ", "דּוֹרְמַסְקִנָה", "וְלָא", "אֲכַל."] ∧
     (words.drop 37).take 4 = ["אֵין", "הַגּוֹי", "צָרִיךְ", "הָכֵן."]) ∧
    (mayEat false r ≠ mayEat true r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b r : Bool) :
    (inPassage «rebbi-simai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 4 = ["דּוּ", "נְהִג", "כְּשִׁיטַּת", "רַבֵּיהּ."] ∧
     (words.drop 34).take 3 = ["דְּרִבִּי", "סִימַיי", "אֲמַר."] ∧
     (words.drop 37).take 4 = ["אֵין", "הַגּוֹי", "צָרִיךְ", "הָכֵן."]) ∧
    ((mayEat a r = true ∧ mayEat b r = false) ↔ a = false ∧ b = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases r <;> decide

end Talmud.SimaiAndTheTwoVisitors
