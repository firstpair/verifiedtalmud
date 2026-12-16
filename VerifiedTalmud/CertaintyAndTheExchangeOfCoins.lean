import VerifiedTalmud.Catalog
/-! 3:3:2. In the exchange of coins for produce from the preceding mishnah the two cases are certain tithe and demai. Only demai escapes this objection for this recipient. The stated rationale concerns entrusting certain tithe to an am haaretz. Absence of this objection alone does not authorize a transaction. -/
namespace Talmud.CertaintyAndTheExchangeOfCoins
open Catalog

def words : List String := ["הלכה:", "אֲבָל", "לֹא", "יֹאמַר", "כֵּן", "לְעַם", "הָאָרֶץ", "אֶלָּא", "בִדְמַיי.", "הָא", "בְּוַדַּאי", "לֹא", "שֶׁאֵין", "מוֹסְרִין", "וַדַּאי", "לְעַם", "הָאָרֶץ."]

abbrev objection389 (unlearned certain : Bool) := unlearned && certain

theorem textualCase (c : Bool) :
    ((words.drop 1).take 8 = ["אֲבָל", "לֹא", "יֹאמַר", "כֵּן", "לְעַם", "הָאָרֶץ", "אֶלָּא", "בִדְמַיי."]) ∧
    (objection389 true c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (u : Bool) :
    ((words.drop 9).take 8 = ["הָא", "בְּוַדַּאי", "לֹא", "שֶׁאֵין", "מוֹסְרִין", "וַדַּאי", "לְעַם", "הָאָרֶץ."]) ∧
    (objection389 u true ≠ objection389 u false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.CertaintyAndTheExchangeOfCoins
