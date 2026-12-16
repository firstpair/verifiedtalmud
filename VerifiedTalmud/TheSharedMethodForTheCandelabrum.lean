import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:5. The preceding exchange identifies Rav Yosef and Rav Pappa bar Ḥanin. The following explanation varies the resemblance to gold required by the two sages, here restricted to the listed materials and modeled by metal and substantial value. The two masters in the order of the preceding baraita are Rabbi Yehuda HaNasi and Rabbi Yosei son of Rabbi Yehuda. Both use generalization and detail. Silver meets even the narrower test. -/
namespace Talmud.TheSharedMethodForTheCandelabrum
open Catalog

def words : List String := ["א\"ל", "מאי", "דעתך", "א\"ל", "בין", "מר", "ובין", "מר", "כללי", "ופרטי", "דרשי"]

abbrev like707 (metal precious required : Bool) := metal && (!required || precious)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 1 = ["א\"ל"]) else
  if p = «rav-pappa-bar-hanin-menachot» then decide ((words.drop 3).take 1 = ["א\"ל"]) else
  if p = «rabi» then decide ((words.drop 5).take 1 = ["מר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 7).take 1 = ["מר"]) else
  false

theorem textualCase (m p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa-bar-hanin-menachot» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 3 = ["א\"ל", "מאי", "דעתך"]) ∧
    (like707 m p true ≠ like707 m p false ↔ m = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (m p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa-bar-hanin-menachot» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 3).take 8 = ["א\"ל", "בין", "מר", "ובין", "מר", "כללי", "ופרטי", "דרשי"]) ∧
    ((like707 m p true = true ∧ like707 m p false = true) ↔ m = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.TheSharedMethodForTheCandelabrum
