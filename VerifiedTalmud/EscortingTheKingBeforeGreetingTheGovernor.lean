import VerifiedTalmud.Catalog
/-! 103a:3. Rabbi Ḥanina explains Rabbi Yehoshua ben Ḥananya’s view. The two indices are the positions of the ceremonies, independent of when the dignitaries arrive or leave. Havdala escorts the departing Shabbat and kiddush welcomes the Festival. Number just these two positions from one. -/
namespace Talmud.EscortingTheKingBeforeGreetingTheGovernor
open Catalog

def words : List String := ["אמר", "ר'", "חנינא", "משל", "דר'", "יהושע", "בן", "חנניה", "למלך", "שיוצא", "ואפרכוס", "נכנס", "מלווין", "את", "המלך", "ואח\"כ", "יוצאים", "לקראת", "אפרכוס"]

abbrev escort792 (leave greet : Nat) := leave < greet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 1 = ["חנינא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "חנניה"]) else
  false

theorem textualCase (k g : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 12 = ["אמר", "ר'", "חנינא", "משל", "דר'", "יהושע", "בן", "חנניה", "למלך", "שיוצא", "ואפרכוס", "נכנס"]) ∧
    (escort792 k g → ¬ escort792 g k ∧ k ≠ g) := by
  refine ⟨by decide, ?_⟩
  unfold escort792
  omega

theorem consequence (h k : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 7 = ["מלווין", "את", "המלך", "ואח\"כ", "יוצאים", "לקראת", "אפרכוס"]) ∧
    (1 ≤ h → k ≤ 2 → (escort792 h k ↔ h = 1 ∧ k = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold escort792
  omega

end Talmud.EscortingTheKingBeforeGreetingTheGovernor
