import VerifiedTalmud.Catalog
/-! 3:2:6. Treat the disputed attribution and Rabbi Akiva’s household loaves as alternative one-item supplements. If the attributed item brings the total to ten, counting the loaves instead also gives ten and fixes the common base at nine. On that common base, counting both supplements or omitting both fails to give ten. Exactly one must be used. -/
namespace Talmud.MeirAndTheTenthKindOfProduce
open Catalog

def words : List String := ["אִית", "דְּתַנֵּי", "לָהּ", "בְשֵׁם", "רִבִּי", "מֵאִיר.", "אִית", "דְּלָא", "תַנֵּי", "לָהּ", "בְשֵׁם", "רִבִּי", "מֵאִיר.", "מָאן", "דְּתַנֵּי", "לָהּ", "בְּשֵׁם", "רִבִּי", "מֵאִיר", "אִית", "לֵיהּ", "עֲשָׂרָה", "דְּבָרִים", "מְקַדְּשִׁין.", "מָאן", "דְּלָא", "תַנֵּי", "לָהּ", "בְּשֵׁם", "רִבִּי", "מֵאִיר", "מְנָן", "אִית", "לֵיהּ", "עֲשָׂרָה", "דְּבָרִים", "מְקַדְּשִׁין.", "רִבִּי", "מֵאִיר", "כְּרִבִּי", "עֲקִיבָה.", "דְּרִבִּי", "עֲקִיבָה", "אָמַר", "אַף", "כִּכָּרוֹת", "שֶׁלְּבַעַל", "הַבַּיִת."]

def total (base : Nat) (attributed bread : Bool) := base + (if attributed then 1 else 0) + (if bread then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 2 = ["רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-akiva» then decide ((words.drop 39).take 2 = ["כְּרִבִּי", "עֲקִיבָה."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 11 = ["מָאן", "דְּתַנֵּי", "לָהּ", "בְּשֵׁם", "רִבִּי", "מֵאִיר", "אִית", "לֵיהּ", "עֲשָׂרָה", "דְּבָרִים", "מְקַדְּשִׁין."] ∧
     (words.drop 41).take 7 = ["דְּרִבִּי", "עֲקִיבָה", "אָמַר", "אַף", "כִּכָּרוֹת", "שֶׁלְּבַעַל", "הַבַּיִת."]) ∧
    (total n true false = 10 → total n false true = 10 ∧ n = 9) := by
  refine ⟨by decide, ?_⟩
  simp [total]

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 13 = ["מָאן", "דְּלָא", "תַנֵּי", "לָהּ", "בְּשֵׁם", "רִבִּי", "מֵאִיר", "מְנָן", "אִית", "לֵיהּ", "עֲשָׂרָה", "דְּבָרִים", "מְקַדְּשִׁין."] ∧
     (words.drop 37).take 4 = ["רִבִּי", "מֵאִיר", "כְּרִבִּי", "עֲקִיבָה."]) ∧
    (total 9 a b = 10 ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MeirAndTheTenthKindOfProduce
