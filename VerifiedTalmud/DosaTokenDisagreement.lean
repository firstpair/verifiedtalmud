import VerifiedTalmud.Catalog
/-! 1:1:17. Compare whether at least one means of redemption is available, assuming an ordinary eligible coin is accepted by both sides. Given an ordinary coin, the dispute still concerns the token but no longer determines whether a means is available. -/
namespace Talmud.DosaTokenDisagreement
open Catalog

def words : List String := ["מַתְנִיתִין", "דְּלָא", "כְרִבִּי", "יוֹסֵי.", "דְּתַנֵּי", "מְחַלְלִין", "מַעֲשֵׂר", "שֵׁינִי", "עַל", "אַסֵּימוֹן", "דִּבְרֵי", "רִבִּי", "דּוֹסָא", "וַחֲכָמִים", "אוֹסְרִין.", "מַה", "טַעֲמָא", "דְּרִבִּי", "דוֹסָא.", "וְצַרְתָּ", "הַכֶּסֶף", "דָּבָר", "שֶׁהוּא", "נִצְרָר", "מֵחֲבֵירוֹ", "וְיֵשׁ", "לוֹ", "צוּרָה", "וְיוֹצֵא", "עַל", "גַּב", "צוּרָתוֹ.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "דִּבְרֵי", "רִבִּי", "יוֹסֵי", "מְחַלְלִין", "מַעֲשֵׂר", "עַל", "לִיטְרָא", "שֶּׁלְכֶּסֶף.", "אִילּוּ", "אָמַר", "כֶּסֶף", "הֲוִינָן", "אָמְרִין", "כְּשֵׁם", "שֶׁאָמַר", "כֶּסֶף", "כָּךְ", "אָמַר", "זָהָב.", "אִילּוּ", "אָמַר", "כֶּסֶף", "הֲוִינָן", "מָרִין", "לְהוֹצִיא", "שִׁבְרֵי", "קְעָרוֹת", "וּמִתַּמְחוּיִין", "הֲוֵי", "מֵהֶן", "לִיטְרָא", "שֶּׁלְכֶּסֶף."]

abbrev coinGround (ordinary token : Bool) := ordinary || token

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa-b-harkinas» then decide ((words.drop 12).take 1 = ["דּוֹסָא"]) else
  false

theorem textualCase (c t : Bool) :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     (words.drop 5).take 10 = ["מְחַלְלִין", "מַעֲשֵׂר", "שֵׁינִי", "עַל", "אַסֵּימוֹן", "דִּבְרֵי", "רִבִּי", "דּוֹסָא", "וַחֲכָמִים", "אוֹסְרִין."]) ∧
    (coinGround c t ≠ c ↔ c = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     (words.drop 15).take 4 = ["מַה", "טַעֲמָא", "דְּרִבִּי", "דוֹסָא."] ∧
     (words.drop 25).take 7 = ["וְיֵשׁ", "לוֹ", "צוּרָה", "וְיוֹצֵא", "עַל", "גַּב", "צוּרָתוֹ."]) ∧
    (coinGround true t = coinGround true (!t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.DosaTokenDisagreement
