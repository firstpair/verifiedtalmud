import VerifiedTalmud.Catalog
/-! 10:3:3–4. Rabbi Yehoshua ben Levi wants it thick, as a reminder of clay. Others teach it soft, as a reminder of blood; Issi is left unlinked. One recalls the Passover offering and one the Festival offering. -/
namespace Talmud.ThickHarosetTwoDishes
open Catalog

def paragraph3 : List String := ["תַּגָּרֵי", "יְרוּשָׁלֵם", "הָיוּ", "אוֹמְרִים.", "בּוֹאוּ", "וּטְלוּ", "לָכֶם", "תַּבְלֵי", "מִצְוָה.", "בְּנֵי", "בֵייתֵיהּ", "דְּאִיסִּי", "בְשֵׁם", "אִיסִּי.", "וְלָמְּה", "נִקְרֵא", "שְׁמָהּ", "(דּוּכָה.", "דּוּ", "הָכָא", "עִימָּן)", "[רוֹבָה.", "שֶׁהִיא", "רַבָּה", "עִמּוֹ].", "רִבִּי", "יְהוֹשֻׁעַ", "בֵּן", "לֵוִי", "אָמַר.", "צְרִיכָה", "שֶׁתְּהֵא", "עַבַה.", "מִילְּתֵיהּ", "אָמְרָה.", "זֵיכֶר", "לַטִּיט.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "צְרִיכָה", "שֶׁתְּהֵא", "רַכָּה.", "מִילְּתֵיהּ", "אָמַר.", "זֵיכֶר", "לַדָּם."]
def paragraph4 : List String := ["תַּנֵּי", "וּבִגְבוּלִין", "צְרִיכִין", "שְׁנֵי", "תַבְשִׁילִין", "אֶחָד", "זֵיכֶר", "לַפֶּסַח", "וְאֶחָד", "זֵיכֶר", "לַחֲגִיגָה."]

def words : List String := paragraph3 ++ paragraph4
abbrev fits (thick recallsClay : Bool) := thick == recallsClay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 25).take 5 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֵּן", "לֵוִי", "אָמַר."]) else
  false

theorem textualCase (t c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 30).take 3 = ["צְרִיכָה", "שֶׁתְּהֵא", "עַבַה."] ∧
     (words.drop 35).take 2 = ["זֵיכֶר", "לַטִּיט."] ∧
     (words.drop 40).take 3 = ["צְרִיכָה", "שֶׁתְּהֵא", "רַכָּה."] ∧
     (words.drop 45).take 2 = ["זֵיכֶר", "לַדָּם."]) ∧
    (fits t c = true ↔ t = c) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem consequence (p h : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 48).take 10 = ["וּבִגְבוּלִין", "צְרִיכִין", "שְׁנֵי", "תַבְשִׁילִין", "אֶחָד", "זֵיכֶר", "לַפֶּסַח", "וְאֶחָד", "זֵיכֶר", "לַחֲגִיגָה."]) ∧
    (p = 1 → h = 1 → p + h = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThickHarosetTwoDishes
