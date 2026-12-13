import VerifiedTalmud.Catalog
/-! 6:2:3. Count ripe and unripe grapes in both readings. Accepting the blossom as fruit changes the test at exactly one of the three stages. The opening clause is repeated word for word up to its object. The fourth word changes from unripe grapes to blossoms. This checks the precise division between repeated wording and the two objects. -/
namespace Talmud.YoseAndTheStagesOfTheGrape
open Catalog

def words : List String := ["לַחִים", "לְרַבּוֹת", "אֶת", "הַבּוֹסֵר.", "לַחִים", "לְרַבּוֹת", "אֶת", "הַסְּמָדַר.", "מַתְנִיתָא", "דְּרִבִּי", "יוֹסֵי.", "דְּרִבִּי", "יוֹסֵי", "אָמַר.", "סְמָדַר", "אָסוּר", "בַּנָּזִיר", "מִפְּנֵי", "שֶׁהוּא", "פֶּרִי.", "יֵשׁ", "אוֹכֵל", "אֶשְׁכּוֹל", "וְחַיָיב", "מִשּׁוּם", "עֲנָבִים", "לַחִים", "וִיבֵישִׁים", "וְחַרְצַנִּים", "וְזַגִּין.", "שְׁרִיָין", "לְשֵׁם", "מִשְׁרָה.", "סְחָטוֹ", "לְשֵׁם", "יַיִן.", "וְהִתְרוּ", "בוֹ", "מִשּׁוּם", "מִכָּל", "אֲשֶׁר", "יֵצֵא", "מִגֶּפֶן", "הַיַּיִן.", "וגו׳."]

inductive Stage where
 | bloom | unripe | ripe
 deriving DecidableEq
def covered (e : Bool) (s : Stage) := s != .bloom || e

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 2 = ["דְּרִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (s : Stage) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["לַחִים", "לְרַבּוֹת", "אֶת", "הַבּוֹסֵר."] ∧
     (words.drop 4).take 4 = ["לַחִים", "לְרַבּוֹת", "אֶת", "הַסְּמָדַר."] ∧
     (words.drop 14).take 6 = ["סְמָדַר", "אָסוּר", "בַּנָּזִיר", "מִפְּנֵי", "שֶׁהוּא", "פֶּרִי."]) ∧
    (covered true s ≠ covered false s ↔ s = .bloom) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["לַחִים", "לְרַבּוֹת", "אֶת", "הַבּוֹסֵר."] ∧
     (words.drop 4).take 4 = ["לַחִים", "לְרַבּוֹת", "אֶת", "הַסְּמָדַר."]) ∧
    (words.take 3 = (words.drop 4).take 3 ∧ words[3]? ≠ words[7]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseAndTheStagesOfTheGrape
