import VerifiedTalmud.Catalog
/-! 4:6:11. The cedar group denotes bed sides and the sycamore group legs. Record count first and whether the referent is a side second. The speaker calls his report a dream but the elder disputes that description. Within the two fourfold images, identifying the bed part suffices to recover the corresponding tree. Leave the elder unnamed here. -/
namespace Talmud.TheCedarsAndTheSycamoresOfTheBed
open Catalog

def words : List String := ["חַד", "כּוּתַיי", "אֲמַר", "אֲנָא", "אֵזִיל", "מַפְלֵי", "בְּהָדֵין", "סַבָּא", "דִיהוּדָאֵי.", "אֲתָא", "לְגַבֵּיהּ", "אֲמַר", "לֵיהּ", "חֲמִית", "בְּחֶילְמַאי", "אַרְבָּעָה", "אֲרָזִין", "וְאַרְבַּע", "שִׁיקְמִין", "מַקְנִיתָא", "אִדְרָא", "תוֹרְתָא", "וְהַהוּא", "גַבְרָא", "יְתִיב", "מִדְרָךְ.", "אֲמַר", "לֵיהּ", "תִיפַּח", "רוּחֵיהּ", "דְּהַהוּא", "גַבְרָא", "לֵית", "הָדֵין", "חֲלָם.", "אֲפִילוּ", "כֵן", "לֵית", "אַתְּ", "נְפִיק", "רֵיקָן.", "אַרְבַּעְתֵּי", "אַרְזֵי", "אַרְבַּעְתֵּי", "שִׁיטָּתֵיהּ", "דְּעַרְסָא.", "אַרְבָּעָה", "שִׁקְמֵי", "אַרְבַּעְתֵּי", "כּוֹרְעֲתָא", "דְּעַרְסָא.", "מַקְנִיתָה", "מַרְגְּלָתָא.", "אִדְרָא", "בְּרָא", "דְתִבְנָא.", "תּוֹרְתָא", "אֶצְבְּעָתָא.", "וְהוּא", "גַבְרָא", "יְתִיב", "מִדְרָךְ.", "וְהוּא", "גַבְרָא", "רְבִיע", "בְּגַוֵּיהּ", "לָא", "חֲיַי", "וְלָא", "מֲיִית.", "וְכֵן", "הֲוָות", "לֵיהּ."]

inductive Image1104 where
  | cedar | sycamore
  deriving DecidableEq, BEq
open Image1104
def reading1104 (i : Image1104) : Nat × Bool := (4, i == cedar)

theorem textualCase  :
    ((words.drop 41).take 10 = ["אַרְבַּעְתֵּי", "אַרְזֵי", "אַרְבַּעְתֵּי", "שִׁיטָּתֵיהּ", "דְּעַרְסָא.", "אַרְבָּעָה", "שִׁקְמֵי", "אַרְבַּעְתֵּי", "כּוֹרְעֲתָא", "דְּעַרְסָא."]) ∧
    ((reading1104 cedar).1 = (reading1104 sycamore).1 ∧ (reading1104 cedar).2 ≠ (reading1104 sycamore).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Image1104) :
    ((words.drop 41).take 10 = ["אַרְבַּעְתֵּי", "אַרְזֵי", "אַרְבַּעְתֵּי", "שִׁיטָּתֵיהּ", "דְּעַרְסָא.", "אַרְבָּעָה", "שִׁקְמֵי", "אַרְבַּעְתֵּי", "כּוֹרְעֲתָא", "דְּעַרְסָא."]) ∧
    ((reading1104 a).2 = (reading1104 b).2 ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheCedarsAndTheSycamoresOfTheBed
