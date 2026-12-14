import VerifiedTalmud.Catalog
/-! 10:11:5–6. Rebbi Ḥuna names five, seven or nine knots; the model checks only that each count is odd and at least five. Rebbi Yudan reconciles the prohibition with the Jerusalem custom: one source speaks before a person was hurt, the other after. The first flag marks a person already hurt, the second a verse with the Name recited over a wound. -/
namespace Talmud.MadderKnotsAndTheSongOfTheAfflicted
open Catalog

def paragraph5 : List String := ["אָמַר", "רִבִּי", "הוּנָא.", "הָדָא", "פוּאָה", "עִיקָּר", "טַב", "הִיא", "סַגִּין", "כַּד", "אִית", "בָּהּ", "חֲמִשָּׁה", "אוֹ", "שִׁבְעָה", "אוֹ", "תִּשְׁעָה", "קִיטְרִין", "וּבִלְבַד", "דְּלָא", "יִתֵּן", "מוֹיי."]
def paragraph6 : List String := ["אֵין", "קוֹרִין", "פָּסוּק", "עַל", "גַּבֵּי", "מַכָּה", "בַשֵּׁם.", "וְהָהֵן", "דְּקָרָא", "עַל", "יַבְרוּחָא", "אָסוּר.", "בּוֹא", "וּקְרָא", "פָּסוּק", "זֶה", "עַל", "בְּנוֹ", "שֶׁהוּא", "מִתְבְּעִת.", "תֵּן", "עָלָיו", "סֵפֶר", "אוֹ", "תְפִילִּין", "בִּשְׁבִיל", "שֶׁיִּשָׁן.", "אָסוּר.", "וְהָתַנֵּי.", "אוֹמְרִים", "הָיוּ", "שִׁיר", "שֶׁלְפְּגָעִים", "בִּירוּשָׁלִַם.", "אָמַר", "רִבִּי", "יוּדָן.", "כָּאן", "עַד", "שֶׁלֹּא", "נִפְגָּע", "וְכָאן", "מִשֶּׁנִּפְגָּע.", "אֵי", "זֶהוּ", "שִׁיר", "פְּגָעִים.", "מָה", "רַבּוּ", "צָרָיי", "וְכָל", "הַמִּזְמוֹר.", "יוֹשֵׁב", "בְּסֵתֶר", "עֶלְיוֹן", "עַד", "כִּי", "אַתָּה", "יְי", "מַחְסִי."]

def words : List String := paragraph5 ++ paragraph6
abbrev goodKnots (n : Nat) : Prop := n = 5 ∨ n = 7 ∨ n = 9
abbrev mayRecite (alreadyHurt usesName : Bool) := !alreadyHurt && !usesName

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 1).take 2 = ["רִבִּי", "הוּנָא."]) else
  if p = «rabbi-yudan» then decide ((words.drop 57).take 2 = ["רִבִּי", "יוּדָן."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 12).take 6 = ["חֲמִשָּׁה", "אוֹ", "שִׁבְעָה", "אוֹ", "תִּשְׁעָה", "קִיטְרִין"]) ∧
    (goodKnots n → n % 2 = 1 ∧ 5 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold goodKnots
  omega

theorem consequence (n : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 59).take 6 = ["כָּאן", "עַד", "שֶׁלֹּא", "נִפְגָּע", "וְכָאן", "מִשֶּׁנִּפְגָּע."]) ∧
    (mayRecite false false = true ∧ mayRecite true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MadderKnotsAndTheSongOfTheAfflicted
