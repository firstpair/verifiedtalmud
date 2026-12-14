import VerifiedTalmud.Catalog
/-! 80a:11. The numbers are the measures of the Rabbis and of Rabbi Yehuda. As read, Rabbi Yehuda’s measure is larger, contrary to the rule that the Rabbis’ measure is the larger one. Read Rabbi Yehuda’s measure as enough to plaster the foot of a small stove, which is smaller, so the Rabbis’ measure stays the larger. -/
namespace Talmud.RabbiYehudasMeasureForEarthenware
open Catalog

def words : List String := ["חרסית", "כדי", "לעשות", "פי", "כור", "כו':", "למימרא", "דשיעורא", "דרבי", "יהודה", "נפיש", "הא", "קיי\"ל", "דשיעורא", "דרבנן", "נפיש", "דתנן", "רבי", "יהודה", "אומר", "כדי", "ליטול", "הימנו", "מדת", "מנעל", "לקטן", "אימא", "כדי", "לסוד", "פיטפוט", "כירה", "קטנה:"]

abbrev rabbisLarger (rabbis yehuda : Nat) : Bool := decide (yehuda < rabbis)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (r y : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 5 = ["למימרא", "דשיעורא", "דרבי", "יהודה", "נפיש"]) ∧
    (rabbisLarger r y = true → y < r) := by
  refine ⟨by decide, ?_⟩
  simp [rabbisLarger]

theorem consequence (r y : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["אימא", "כדי", "לסוד", "פיטפוט", "כירה"]) ∧
    (y < r → rabbisLarger r y = true) := by
  refine ⟨by decide, ?_⟩
  simp [rabbisLarger]

end Talmud.RabbiYehudasMeasureForEarthenware
