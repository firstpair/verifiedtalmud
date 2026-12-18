import VerifiedTalmud.Catalog
import VerifiedTalmud.BloodAndFleshMutualConditions
/-! 77a:16. The twenty words from the verse through Rabbi Yehoshua’s two conditions match the earlier quotation. Together the two implications require the two availability flags to agree. By the earlier proof, the first condition alone allows one configuration excluded by the pair. Blood is available while flesh is absent. -/
namespace Talmud.YehoshuaMutualConditions
open Catalog

def words : List String := ["נימא", "מתניתין", "דלא", "כרבי", "יהושע", "דתניא", "(דברים", "יב,", "כז)", "ועשית", "עולותיך", "הבשר", "והדם", "רבי", "יהושע", "אומר", "אם", "אין", "דם", "אין", "בשר", "אם", "אין", "בשר", "אין", "דם"]

def common := (words.drop 6).take 20

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 13).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (b f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 13).take 13 = ["רבי", "יהושע", "אומר", "אם", "אין", "דם", "אין", "בשר", "אם", "אין", "בשר", "אין", "דם"]) ∧
    (common = (BloodAndFleshMutualConditions.words.drop 6).take 20 ∧ (BloodAndFleshMutualConditions.compatible b f = true ↔ b = f)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(BloodAndFleshMutualConditions.textualCase b f).2.2⟩

theorem consequence (b f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 16).take 10 = ["אם", "אין", "דם", "אין", "בשר", "אם", "אין", "בשר", "אין", "דם"]) ∧
    (common = (BloodAndFleshMutualConditions.words.drop 6).take 20 ∧ (((!f || b) = true ∧ BloodAndFleshMutualConditions.compatible b f = false) ↔ b = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(BloodAndFleshMutualConditions.consequence b f).2.2⟩

end Talmud.YehoshuaMutualConditions
