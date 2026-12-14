import VerifiedTalmud.Catalog
/-! 33a:17–18. The flags record old age and learning. His reading includes every aged person. Count one practice each for Abaye, Rava and Rav Naḥman. -/
namespace Talmud.RisingBeforeAge
open Catalog

def paragraph17 : List String := ["איסי", "בן", "יהודה", "אומר", "מפני", "שיבה", "תקום", "ואפילו", "כל", "שיבה", "במשמע", "אמר", "ר'", "יוחנן", "הלכה", "כאיסי", "בן", "יהודה", "ר'", "יוחנן", "הוה", "קאי", "מקמי", "סבי", "דארמאי", "אמר", "כמה", "הרפתקי", "עדו", "עלייהו", "דהני", "רבא", "מיקם", "לא", "קאי", "הידור", "עבד", "להו"]
def paragraph18 : List String := ["אביי", "יהיב", "ידא", "לסבי", "רבא", "משדר", "שלוחיה", "רב", "נחמן", "משדר", "גוזאי", "אמר", "אי", "לאו", "תורה", "כמה", "נחמן", "בר", "אבא", "איכא", "בשוקא"]

def words : List String := paragraph17 ++ paragraph18
abbrev issiRises (aged _learned : Bool) := aged

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 0).take 3 = ["איסי", "בן", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  if p = «abaye» then decide ((words.drop 38).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 42).take 2 = ["רבא", "משדר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 45).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (a l : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 4 = ["ואפילו", "כל", "שיבה", "במשמע"]) ∧
    (issiRises a l = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

theorem consequence (a r n : Nat) :
    (inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 38).take 11 = ["אביי", "יהיב", "ידא", "לסבי", "רבא", "משדר", "שלוחיה", "רב", "נחמן", "משדר", "גוזאי"]) ∧
    (a = 1 → r = 1 → n = 1 → a + r + n = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RisingBeforeAge
