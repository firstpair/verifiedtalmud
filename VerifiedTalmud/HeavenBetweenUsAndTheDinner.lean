import VerifiedTalmud.Catalog
/-! 11:12:3–4. The first flag says she used the “Heaven” formula, the second that mediation failed. They first try to reconcile them; Rav Huna says they arrange a meal so the couple grow used to being together. Only if that fails is he compelled to divorce. Word 0 is “jailed”, 1 “separated”, 2 “taken away”. Rebbi Yose answers that the third was taught at the end of the mishna. Rebbi Yose in this Amoraic exchange is taken to be rabbi-yose-b-zevida by the project’s convention. -/
namespace Talmud.HeavenBetweenUsAndTheDinner
open Catalog

def paragraph3 : List String := ["שָׁמַיִם", "בֵּינִי", "לְבֵינָךְ.", "כַּמָּא", "דִשְׁמַיָּיא", "רְחִיקִין", "מִן", "אַרְעָא", "כֵּן", "תְּהֵא", "הַאי", "אִיתְּתָא", "רְחִיקָה", "מִן", "הַהוּא", "גַבְרָא.", "יַעֲשׂוּ", "דֶרֶךְ", "בַּקָּשָׁה.", "אָמַר", "רַב", "הוּנָא.", "יַעֲשׂוּ", "סְעוּדָה", "וְהֵן", "מִתְרַגְּלִין", "לָבוֹא", "דֶּרֶךְ", "סְעוּדָה."]
def paragraph4 : List String := ["תַּנֵּי.", "כָּלוּי", "אֲנִי", "מִמָּךְ.", "פָּרוּשׁ", "אֲנִי", "מִמָּךְ.", "רִבִּי", "יִרְמְיָה", "בָּעֵי.", "וְלָמָּה", "לֹא", "תַנִּינָן", "נָטוּל.", "אָמַר", "רִבִּי", "יוֹסֵה.", "תַנִּיתָהּ", "בְּסוֹפָאּ.", "וּנְטוּלָה", "אֲנִי", "מִן", "הְיְּהוּדִים."]

def words : List String := paragraph3 ++ paragraph4
abbrev mustDivorce (heavenFormula mediationFailed : Bool) : Bool := heavenFormula && mediationFailed
abbrev formulaTaught (word : Nat) : Bool := decide (word ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 19).take 3 = ["אָמַר", "רַב", "הוּנָא."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 36).take 3 = ["רִבִּי", "יִרְמְיָה", "בָּעֵי."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 43).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵה."]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 22).take 7 = ["יַעֲשׂוּ", "סְעוּדָה", "וְהֵן", "מִתְרַגְּלִין", "לָבוֹא", "דֶּרֶךְ", "סְעוּדָה."]) ∧
    (mustDivorce true false = false ∧ mustDivorce true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 46).take 2 = ["תַנִּיתָהּ", "בְּסוֹפָאּ."]) ∧
    (formulaTaught 2 = true ∧ formulaTaught 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeavenBetweenUsAndTheDinner
