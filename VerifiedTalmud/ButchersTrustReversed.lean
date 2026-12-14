import VerifiedTalmud.Catalog
/-! 93b:15–17. A true flag means the generation follows Rabbi Yehuda’s view about the sinew. Rav Naḥman ties the change to that shift. The second version reports the opposite change. In this model trust differs between periods exactly when the prevailing view differs. -/
namespace Talmud.ButchersTrustReversed
open Catalog

def paragraph15 : List String := ["אין", "הטבחין", "נאמנין", "[וכו']:", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "חזרו", "לומר", "נאמנין"]
def paragraph16 : List String := ["אמר", "רב", "נחמן", "אכשור", "דרי", "מעיקרא", "דהוו", "סברי", "לה", "כרבי", "מאיר", "לא", "הוו", "מהימני", "ולבסוף", "סברי", "כרבי", "יהודה"]
def paragraph17 : List String := ["איכא", "דמתני", "לה", "אסיפא", "וחכמים", "אומרים", "נאמנין", "עליו", "ועל", "החלב", "אמר", "ר'", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "חזרו", "לומר", "אין", "נאמנין", "אמר", "רב", "נחמן", "בזמן", "הזה", "נאמנין"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev trusted (followYehuda : Bool) := followYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 5).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 1 = ["נחמן"]) else
  if p = «rabbi-meir» then decide ((words.drop 23).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 1 = ["יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 3 = ["חזרו", "לומר", "נאמנין"] ∧
     (words.drop 27).take 4 = ["ולבסוף", "סברי", "כרבי", "יהודה"]) ∧
    (trusted y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 4 = ["חזרו", "לומר", "אין", "נאמנין"] ∧
     (words.drop 56).take 3 = ["בזמן", "הזה", "נאמנין"]) ∧
    (trusted a ≠ trusted b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ButchersTrustReversed
