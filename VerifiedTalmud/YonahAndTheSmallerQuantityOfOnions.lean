import VerifiedTalmud.Catalog
/-! 5:2:2. Yonah treats both plants alike. Model the proposed onion exception as waiving the minimum for onions. Only a smaller quantity of onions distinguishes the tests. For the same quantity below the threshold, approval of onions alongside rejection of arum identifies the exception. -/
namespace Talmud.YonahAndTheSmallerQuantityOfOnions
open Catalog

def words : List String := ["הלכה:", "הַטּוֹמֵן", "אֶת", "הַלּוּף.", "עַד", "כְּדוֹן", "לוּף", "בְּצָלִים.", "אָמַר", "רִבִּי", "יוֹנָה", "הִיא", "לוּף", "הִיא", "בְּצָלִים.", "אָמַר", "רִבִּי", "יוֹסֵה", "מִסְתַּבְּרָא", "בִבְצָלִים", "אֲפִילוּ", "פָּחוֹת", "מִיכֵּן", "מוּתָּר", "דְּאִינִין", "שָׁפִין."]

def enough (onions lenient : Bool) (quantity minimum : Nat) := minimum ≤ quantity ∨ (onions = true ∧ lenient = true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 10).take 1 = ["יוֹנָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 17).take 1 = ["יוֹסֵה"]) else
  false

theorem textualCase (o : Bool) (n k : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 11).take 4 = ["הִיא", "לוּף", "הִיא", "בְּצָלִים."] ∧
     (words.drop 19).take 5 = ["בִבְצָלִים", "אֲפִילוּ", "פָּחוֹת", "מִיכֵּן", "מוּתָּר"]) ∧
    ((enough o true n k ∧ ¬ enough o false n k) ↔ o = true ∧ n < k) := by
  refine ⟨by decide, ?_⟩
  cases o <;> simp [enough]

theorem consequence (b : Bool) (n k : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 4).take 4 = ["עַד", "כְּדוֹן", "לוּף", "בְּצָלִים."] ∧
     (words.drop 20).take 4 = ["אֲפִילוּ", "פָּחוֹת", "מִיכֵּן", "מוּתָּר"]) ∧
    (n < k → ((enough true b n k ∧ ¬ enough false b n k) ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [enough, Nat.not_le.mpr h]

end Talmud.YonahAndTheSmallerQuantityOfOnions
