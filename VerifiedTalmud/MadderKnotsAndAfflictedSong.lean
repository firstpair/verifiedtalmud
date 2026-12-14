import VerifiedTalmud.Catalog
/-! 6:2:15–16. He names five, seven and nine knots, and nine is the best. Rabbi Yudan separates the cases. Reciting is barred once a person has been struck and allowed before. -/
namespace Talmud.MadderKnotsAndAfflictedSong
open Catalog

def paragraph15 : List String := ["אָמַר", "רִבִּי", "חוּנָה.", "הָדָא", "פוּאָה", "עִקָּר", "טַב", "סַגִּין", "טַב", "הוּא.", "כַּד", "דְּאִית", "בֵּיהּ", "חֲמִשָּׁה", "קִטְרִין.", "שִׁבְעָה", "קִטְרִין.", "תִּשְׁעָה", "קִטְרִין", "טָבָא", "סַגִּין.", "וּבִלְחוּד", "דְּלָא", "יִתֵּן", "מַיי."]
def paragraph16 : List String := ["אֵין", "קוֹרִין", "פָּסוּק", "עַל", "גַּבֵּי", "מַכָּה", "בַשַּׁבָּת.", "וְהָדֵין", "דְּקָרֵי", "עַל", "יַבְרוּחָה", "אָסוּר.", "בּוֹא", "וּקְרִי", "אֶת", "הַפָּסוּק", "הַזֶּה", "עַל", "בְּנִי", "שֶׁהוּא", "מִתְבְּעִת.", "תֵּן", "עָלָיו", "סֵפֶר", "תֵּן", "עָלָיו", "תְּפִילִּין", "בִּשְׁבִיל", "שֶׁיִּשָׁן.", "אָסוּר.", "וְהָא", "תַנֵּי.", "אוֹמְרִים", "הָיוּ", "שִׁיר", "פְּגוּעִין", "בִּירוּשָׁלִַם.", "אָמַר", "רִבִּי", "יוּדָן.", "כָּאן", "מִשֶּׁנִּפְגָּע", "כָּאן", "עַד", "שֶׁלֹּא", "נִפְגָּע.", "וְאֵי", "זֶהוּ", "שִׁיר", "פְּגוּעִין.", "יי", "מָה", "רַבּוּ", "צָרָיי", "וְכָל", "הַמִּזְמוֹר.", "יוֹשֵׁב", "בְּסֵתֶר", "עֶלְיוֹן", "עַד", "כִּי", "אַתָּה", "יְי", "מַחְסִי", "עֶלְיוֹן", "שַׂמְתָּ", "מְעוֹנֶךָ."]

def words : List String := paragraph15 ++ paragraph16
abbrev mayRecite (recites struck : Bool) := recites && !struck

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "חוּנָה."]) else
  if p = «rabbi-yudan» then decide ((words.drop 62).take 3 = ["אָמַר", "רִבִּי", "יוּדָן."]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 10).take 11 = ["כַּד", "דְּאִית", "בֵּיהּ", "חֲמִשָּׁה", "קִטְרִין.", "שִׁבְעָה", "קִטְרִין.", "תִּשְׁעָה", "קִטְרִין", "טָבָא", "סַגִּין."]) ∧
    (a = 5 → b = 7 → c = 9 → a < b ∧ b < c ∧ c - a = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r s : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 65).take 6 = ["כָּאן", "מִשֶּׁנִּפְגָּע", "כָּאן", "עַד", "שֶׁלֹּא", "נִפְגָּע."]) ∧
    (mayRecite r s = true ↔ r = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.MadderKnotsAndAfflictedSong
