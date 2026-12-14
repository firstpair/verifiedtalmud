import VerifiedTalmud.Catalog
/-! 46a:1–4. The first flag marks the one who broke bread; the second marks Rav Huna’s rule as opposed to Rabbi Shimon ben Yoḥai’s. The host breaks bread and the guest recites Grace, so under this rule the one who broke bread does not bless. -/
namespace Talmud.HostBreaksAndGuestBlesses
open Catalog

def paragraph1 : List String := ["ר'", "זירא", "חלש", "על", "לגביה", "ר'", "אבהו", "קביל", "עליה", "אי", "מתפח", "קטינא", "חריך", "שקי", "עבידנא", "יומא", "טבא", "לרבנן", "אתפח", "עבד", "סעודתא", "לכולהו", "רבנן", "כי", "מטא", "למשרי", "אמר", "ליה", "לר'", "זירא", "לישרי", "לן", "מר", "א\"ל", "לא", "סבר", "לה", "מר", "להא", "דר'", "יוחנן", "דאמר", "בעל", "הבית", "בוצע", "שרא", "להו"]
def paragraph2 : List String := ["כי", "מטא", "לברוכי", "אמר", "ליה", "נבריך", "לן", "מר", "אמר", "ליה", "לא", "סבר", "לה", "מר", "להא", "דרב", "הונא", "דמן", "בבל", "דאמר", "בוצע", "מברך"]
def paragraph3 : List String := ["ואיהו", "כמאן", "סבירא", "ליה"]
def paragraph4 : List String := ["כי", "הא", "דאמר", "ר'", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחי", "בעל", "הבית", "בוצע", "ואורח", "מברך", "בעל", "הבית", "בוצע", "כדי", "שיבצע", "בעין", "יפה", "ואורח", "מברך", "כדי", "שיברך", "בעל", "הבית"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev blesses (brokeBread hunaRule : Bool) := if hunaRule then brokeBread else !brokeBread

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["ר'", "זירא", "חלש"]) else
  if p = «rabbi-abahu» then decide ((words.drop 4).take 3 = ["לגביה", "ר'", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 5 = ["להא", "דר'", "יוחנן", "דאמר", "בעל"]) else
  if p = «rav-huna» then decide ((words.drop 62).take 4 = ["דרב", "הונא", "דמן", "בבל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 80).take 3 = ["שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 61).take 8 = ["להא", "דרב", "הונא", "דמן", "בבל", "דאמר", "בוצע", "מברך"]) ∧
    (blesses b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 83).take 5 = ["בעל", "הבית", "בוצע", "ואורח", "מברך"]) ∧
    (blesses b false = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HostBreaksAndGuestBlesses
