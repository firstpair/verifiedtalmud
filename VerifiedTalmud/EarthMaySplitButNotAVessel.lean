import VerifiedTalmud.Catalog
/-! 8:3:25–26. The first flag says the barrier is earth, the second that it is a vessel. Rav and Samuel say the earth may split before the snake but no vessel may; Rebbi Ḥiyya the Great and Rebbi Simeon ben Rebbi saw it confirmed. Rebbi Yannai put his bed on four beams standing in water, so every leg was guarded; yet he found the snake beside him and said, “the Eternal watches over the simple-minded.” -/
namespace Talmud.EarthMaySplitButNotAVessel
open Catalog

def paragraph25 : List String := ["רַב", "וּשְׁמוּאֵל", "תְּרֵיהוֹן", "אָמְרִין", "נִיתְּנָה", "רְשׁוּת", "לָאָרֶץ", "לִבָּקַּע", "מִפָּנָיו.", "וְלֹא", "נִיתְּנָה", "רְשׁוּת", "לְכֵלִי", "לִבָּקַע", "מִפָּנָיו.", "רִבִּי", "חִיָיה", "רַבָּה", "וְרִבִּי", "שִׁמְעוֹן", "בְּרִבִּי", "הֲווֹן", "יָתְבִין", "בְּחַד", "בַּיִת", "אָזְלוּ", "מַרְמְרִין.", "אָמְרִין", "אֶיפְשַׁר", "דְּהוּא", "מִיתְחֲמֵי", "הָכָא", "וְאִיתְחֲמֵי.", "אָמְרִין", "בָּרוּךְ", "הוּא", "שֶׁבָּחַר", "בָּהֶן", "בָּחֲכָמִים", "שֶׁאָמְרוּ", "נִיתְּנָה", "רְשׁוּת", "לָאָרֶץ", "לִבָּקַּע", "מִפָּנָיו.", "וְלֹא", "נִיתְּנָה", "רְשׁוּת", "לְכֵלִי", "לִיבָּקַע", "מִפָּנָיו."]
def paragraph26 : List String := ["רִבִּי", "יַנַּאי", "הֲוָה", "מִידְחַל", "מִינֵיהּ", "סַגִּין", "וַהֲוָה", "יְהִיב", "עַרְסֵיהּ", "עַל", "אַרְבָּעָה", "מָרוֹשִין", "דְּמַיָין.", "חַד", "זְמָן", "פָּשַׁט", "יָדֵיהּ", "וְאַשְׁכְּחֵיהּ", "גַּבֵּיהּ.", "אָמַר", "אֲרִימוֹן", "מִינֵיהּ", "שׁוֹמֵר", "פְּתָאִים", "יי."]

def words : List String := paragraph25 ++ paragraph26
abbrev snakeCanEmerge (throughEarth throughVessel : Bool) : Bool := throughEarth && !throughVessel
abbrev bedGuarded (legsInWater legs : Nat) : Bool := legsInWater == legs

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רַב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["וּשְׁמוּאֵל"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 15).take 3 = ["רִבִּי", "חִיָיה", "רַבָּה"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 18).take 3 = ["וְרִבִּי", "שִׁמְעוֹן", "בְּרִבִּי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 51).take 2 = ["רִבִּי", "יַנַּאי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 4).take 11 = ["נִיתְּנָה", "רְשׁוּת", "לָאָרֶץ", "לִבָּקַּע", "מִפָּנָיו.", "וְלֹא", "נִיתְּנָה", "רְשׁוּת", "לְכֵלִי", "לִבָּקַע", "מִפָּנָיו."]) ∧
    (snakeCanEmerge true false = true ∧ snakeCanEmerge false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 57).take 7 = ["וַהֲוָה", "יְהִיב", "עַרְסֵיהּ", "עַל", "אַרְבָּעָה", "מָרוֹשִין", "דְּמַיָין."]) ∧
    (bedGuarded n 4 = true → n = 4) := by
  refine ⟨by decide, ?_⟩
  simp [bedGuarded]

end Talmud.EarthMaySplitButNotAVessel
