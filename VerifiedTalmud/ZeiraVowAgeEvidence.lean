import VerifiedTalmud.Catalog
/-! 13:2:9. The cited teaching treats a claim of knowledge before the period and a denial afterward as ineffective. The intervening period is deliberately left open. For the view attributed to Rabbi Yoḥanan and Rabbi Shimon ben Lakish, the two outer cases suffice to decide exactly the times outside the intervening interval. -/
namespace Talmud.ZeiraVowAgeEvidence
open Catalog

def words : List String := ["וְקַשְׁיָא", "דְּרִבִּי", "יוֹחָנָן", "עַל", "דְּרִבִּי", "יְהוֹשֻׁעַ.", "נִישּׂוּאֶיהָ", "תוֹרָה", "הֵפֵר", "נְדָרֶיהָ", "תוֹרָה.", "וְאַתְּ", "אָמַר", "הָכֵין.", "אָמַר", "רִבִּי", "זְעִירָא.", "לֵית", "כָּאן", "הֵפֵר", "נְדָרִים", "מִן", "הָדָא", "דְּרִבִּי", "יוֹחָנָן", "עַל", "הָדָא", "דְרִבִּי", "יְהוֹשֻׁעַ.", "רִבִּי", "נִיסָּא", "שָׁאַל.", "וִיהִי", "כֵן", "בָּאֲסוּרוֹת.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "אֵין", "לוֹקִין", "עָל", "הָאֲסוּרוֹת.", "הֲוֵי", "הַהִיא", "דְתַנִינָן", "תַּמָּן.", "קוֹדֶם", "לַזְּמַן", "הַזֶּה", "אַף", "עַל", "פִּי", "שֶׁאָמְרוּ.", "יוֹדְעִין", "אָנוּ", "לְשֵׁם", "מִי", "נָדַרְנוּ", "וּלְשֵׁם", "מִי", "הִקְדַּשְׁנוּ.", "אֵין", "נִדְרֵיהֶן", "נְדָרִים", "וְאֵין", "הֶקְדֵּישָׁן", "הֶקְדֵּשׁ.", "לְאַחַר", "הַזְּמַן", "הַזֶּה", "אַף", "עַל", "פִּי", "שֶׁאָמְרוּ.", "אֵין", "אָנוּ", "יוֹדְעִין", "לְשֵׁם", "מִי", "נָדַרְנוּ", "וְלֹא", "לְשֵׁם", "מִי", "הִקְדַּשְׁנוּ.", "נִדְרֵיהֶן", "נְדָרִים", "וְהֶקְדֵּישָׁן", "הֶקְדֵּשׁ.", "וְהָדָא", "מַתְנִיתָא", "מַהוּ.", "עַל", "דַּעְתֵּיהּ", "דְּכַהֲנָא", "בְמַחֲלוֹקֶת.", "עַל", "דַּעְתֵין", "דְרִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "דִּבְרֵי", "הַכֹּל."]

inductive Time where | before | within | later deriving DecidableEq
def valid (period : Time) (_understands : Bool) := match period with
  | .before => some false
  | .within => none
  | .later => some true

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 15).take 2 = ["רִבִּי", "זְעִירָא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 99).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 46).take 7 = ["קוֹדֶם", "לַזְּמַן", "הַזֶּה", "אַף", "עַל", "פִּי", "שֶׁאָמְרוּ."] ∧
     (words.drop 61).take 6 = ["אֵין", "נִדְרֵיהֶן", "נְדָרִים", "וְאֵין", "הֶקְדֵּישָׁן", "הֶקְדֵּשׁ."] ∧
     (words.drop 67).take 7 = ["לְאַחַר", "הַזְּמַן", "הַזֶּה", "אַף", "עַל", "פִּי", "שֶׁאָמְרוּ."] ∧
     (words.drop 84).take 4 = ["נִדְרֵיהֶן", "נְדָרִים", "וְהֶקְדֵּישָׁן", "הֶקְדֵּשׁ."]) ∧
    (valid .before true = some false ∧ valid .later false = some true ∧ valid .within true = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Time) (u : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 95).take 10 = ["עַל", "דַּעְתֵין", "דְרִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "דִּבְרֵי", "הַכֹּל."]) ∧
    ((∃ b, valid t u = some b) ↔ t ≠ .within) := by
  refine ⟨by decide, ?_⟩
  cases t <;> simp [valid]

end Talmud.ZeiraVowAgeEvidence
