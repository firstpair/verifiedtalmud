import VerifiedTalmud.Catalog
/-! 20a:9. Encode only the necessary condition stated to Rav Ashi for applying Rami bar Yeḥezkel’s teaching. Scriptural means that the requirement is derived from Torah. For which view of scriptural status are both acceptance and rejection of the exception consistent with the stated limitation? -/
namespace Talmud.AhaBirdRestriction
open Catalog

def words : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "הא", "דתני", "רמי", "בר", "יחזקאל", "אין", "עיקור", "סימנין", "בעוף", "לא", "אמרן", "אלא", "למ\"ד", "אין", "שחיטה", "לעוף", "מן", "התורה"]

abbrev consistentWith (p : Person) (exception scriptural : Bool) := decide (p = «rav-aha-b-rava») && (!exception || !scriptural)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 3).take 1 = ["אחא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 1 = ["אשי"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 10).take 1 = ["רמי"]) else
  false

theorem textualCase (exception scriptural : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 13).take 4 = ["אין", "עיקור", "סימנין", "בעוף"] ∧
     (words.drop 17).take 9 = ["לא", "אמרן", "אלא", "למ\"ד", "אין", "שחיטה", "לעוף", "מן", "התורה"]) ∧
    (consistentWith «rav-aha-b-rava» exception scriptural = false ↔ exception = true ∧ scriptural = true) := by
  refine ⟨by decide, ?_⟩
  cases exception <;> cases scriptural <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 8).take 5 = ["הא", "דתני", "רמי", "בר", "יחזקאל"]) ∧
    ((consistentWith «rav-aha-b-rava» true s && consistentWith «rav-aha-b-rava» false s) = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AhaBirdRestriction
