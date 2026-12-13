import VerifiedTalmud.Catalog
/-! 7:2:1. Of the two implements in the opening restriction, only the gridiron occurs in Rabban Gamliel’s instruction to Tavi. Without a further distinction, the claim that none of the listed implements was ever requested is contradicted by the instruction to Tavi. -/
namespace Talmud.TaviAndTheGridiron
open Catalog

def words : List String := ["משנה:", "אֵין", "צוֹלִין", "אֶת", "הַפֶּסַח", "לֹא", "בִּשְׁפּוּד", "וְלֹא", "בָּאֶסְכָלָה.", "אָמַר", "רִבִּי", "צָדוֹק", "מַעֲשֶׂה", "בְּרַבָּן", "גַּמְלִיאֵל", "שֶׁאָמַר", "לְטָבִי", "עַבְדּוֹ", "צֵא", "וּצְלֵה", "לָנוּ", "אֶת", "הַפֶּסַח", "עַל", "הָאֶסְכָלָה.", "נָגַע", "בְּחַרְסוֹ", "שֶׁל", "תַּנּוּר", "יִקְלוֹף", "אֶת", "מְקוֹמוֹ.", "נָטַף", "מֵרוֹטְבּוֹ", "עַל", "הַחֶרֶס", "וְחָזַר", "עָלָיו", "יִטּוֹל", "אֶת", "מְקוֹמוֹ.", "נָטַף", "מֵרוֹטְבּוֹ", "עַל", "הַסּוֹלֶת", "יִקְמוֹץ", "אֶת", "מְקוֹמוֹ:"]

inductive Method where | spit | grid deriving DecidableEq
def rejected : Method → Bool
  | .spit | .grid => true
def instructed : Method → Bool
  | .grid => true
  | .spit => false

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 13).take 2 = ["בְּרַבָּן", "גַּמְלִיאֵל"]) else
  if p = «tavi» then decide ((words.drop 16).take 1 = ["לְטָבִי"]) else
  false

theorem textualCase (m : Method) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «tavi» = true ∧
     (words.drop 1).take 8 = ["אֵין", "צוֹלִין", "אֶת", "הַפֶּסַח", "לֹא", "בִּשְׁפּוּד", "וְלֹא", "בָּאֶסְכָלָה."] ∧
     (words.drop 15).take 10 = ["שֶׁאָמַר", "לְטָבִי", "עַבְדּוֹ", "צֵא", "וּצְלֵה", "לָנוּ", "אֶת", "הַפֶּסַח", "עַל", "הָאֶסְכָלָה."]) ∧
    ((rejected m = true ∧ instructed m = true) ↔ m = .grid) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «tavi» = true ∧
     (words.drop 5).take 4 = ["לֹא", "בִּשְׁפּוּד", "וְלֹא", "בָּאֶסְכָלָה."] ∧
     (words.drop 18).take 7 = ["צֵא", "וּצְלֵה", "לָנוּ", "אֶת", "הַפֶּסַח", "עַל", "הָאֶסְכָלָה."]) ∧
    (¬ ∀ m, rejected m = true → instructed m = false) := by
  refine ⟨by decide, ?_⟩
  intro h
  have bad := h .grid rfl
  contradiction

end Talmud.TaviAndTheGridiron
