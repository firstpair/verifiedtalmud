import VerifiedTalmud.Catalog
/-! 1:7:6. The flags mark each of the two plants as a tree. The reason given is a tree on a tree. Rabbi Yudan sets this teaching against Rabbi Levi’s reading of the verse. A true flag marks grafting. -/
namespace Talmud.OliveGraftAndSons
open Catalog

def words : List String := ["תַּנֵּי", "אֵין", "מַרְכִּיבִין", "זֵתִים", "בְּרֶכֶב", "שֶׁל", "תְּמָרָה", "מִפְּנֵי", "שֶׁהוּא", "אִילָן", "בְּאִילָן.", "רִבִּי", "יוּדָן", "בָּעֵי", "וְלֵית", "הָדָא", "פְלִיגָא", "עַל", "רִבִּי", "לֵוִי.", "אֶשְׁתְּךָ", "כְּגֶפֶן", "פּוֹרִיָּה", "בְּיַרְכְּתֵי", "בֵיתֶךָ", "בָּנֶיךָ", "כִּשְׁתִּילֵי", "זֵתִים", "סָבִיב", "לְשׁוּלְחָנֶךָ.", "מַה", "זֵיתִים", "אֵין", "בָּהֶן", "הַרְכָּבָה", "אַף", "בָּנֶיךָ", "לֹא", "יְהֵא", "בְהֶן", "פְּסוֹלֶת.", "הָא", "מִכְלָל", "שֶׁיֵּשׁ", "בָּהֶן", "פְּסוֹלֶת.", "שַׁנְיָיא", "הִיא", "הָכָא", "שֶׁהוּא", "עָתִיד", "לְמָתְקָהּ.", "כְּהָדָא", "רִבִּי", "שִׁמְעוֹן", "בְּרִבִּי", "הֲוָה", "מַשְׁקֶי", "פֶּרְסִתְקֵיהּ", "יַיִן", "מְבוּשָּׁל", "בִּשְׁבִיל", "לְמָתְקָהּ."]

abbrev forbiddenGraft (firstTree secondTree : Bool) := firstTree && secondTree
abbrev flawless (grafted : Bool) := !grafted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 12).take 1 = ["יוּדָן"]) else
  if p = «rabbi-levi» then decide ((words.drop 19).take 1 = ["לֵוִי."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 1).take 10 = ["אֵין", "מַרְכִּיבִין", "זֵתִים", "בְּרֶכֶב", "שֶׁל", "תְּמָרָה", "מִפְּנֵי", "שֶׁהוּא", "אִילָן", "בְּאִילָן."]) ∧
    (forbiddenGraft a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 30).take 11 = ["מַה", "זֵיתִים", "אֵין", "בָּהֶן", "הַרְכָּבָה", "אַף", "בָּנֶיךָ", "לֹא", "יְהֵא", "בְהֶן", "פְּסוֹלֶת."]) ∧
    (flawless g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.OliveGraftAndSons
