import VerifiedTalmud.Catalog
/-! 5:3:7. Model the reading offered by Rabbi Yose by collapsing repetitions tied explicitly to one loaf. A count difference first appears with two utterances. In the two-utterance illustration, one charge points to reference to the specific loaf, while two charges identify the separate reading. This compares the offered example without settling all repeated deposit oaths. -/
namespace Talmud.YoseAndTheRepeatedReferenceToALoaf
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בָעֵי.", "שְׁבוּעָה", "שְׁבוּעָה", "אֵין", "לְךָ", "בְיָדִי.", "מָהוּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "כִּכָּר", "זוֹ.", "שְׁבוּעָה", "שֶׁלֹּא", "אוּכְלֶינָּה.", "וַאֲכָלָהּ.", "חַיָיב", "אַחַת.", "מִפְּנֵי", "שֶׁהִזְכִּיר", "זוֹ.", "הָא", "לֹא", "הִזְכִּיר", "זוֹ", "חַיָיב", "בְּכָל", "אַחַת", "וְאַחַת.", "אַף", "בִּשְׁבוּעַת", "בִּיטּוּי", "כֵן.", "שְׁבוּעָה", "שֶׁאוֹכַל", "נְבֵילָה", "וּפַת", "חִיטִּין", "וּפַת", "שְׂעוֹרִין", "וּפַת", "כּוּסְמִין.", "מֵאַחַר", "שֶׁפָּטוֹר", "עַל", "הַנְּבֵילָה", "פָּטוּר", "עַל", "הַשְׂאָר."]

def charges (specified : Bool) (n : Nat) := if specified then min n 1 else n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 14).take 11 = ["שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "כִּכָּר", "זוֹ.", "שְׁבוּעָה", "שֶׁלֹּא", "אוּכְלֶינָּה.", "וַאֲכָלָהּ.", "חַיָיב", "אַחַת."] ∧
     (words.drop 28).take 8 = ["הָא", "לֹא", "הִזְכִּיר", "זוֹ", "חַיָיב", "בְּכָל", "אַחַת", "וְאַחַת."]) ∧
    (charges true n < charges false n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [charges] <;> omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 25).take 3 = ["מִפְּנֵי", "שֶׁהִזְכִּיר", "זוֹ."] ∧
     (words.drop 28).take 8 = ["הָא", "לֹא", "הִזְכִּיר", "זוֹ", "חַיָיב", "בְּכָל", "אַחַת", "וְאַחַת."]) ∧
    ((charges s 2 = 1 ↔ s = true) ∧ (charges s 2 = 2 ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YoseAndTheRepeatedReferenceToALoaf
