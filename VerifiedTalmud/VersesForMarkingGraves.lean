import VerifiedTalmud.Catalog
/-! 5a:19–21. Each line gives two sages’ verses: Abaye and Rav Pappa; Rav Ḥinnana and Rabbi Yehoshua son of Rav Idi; Mar Zutra and Rav Ashi. Rav Ḥinnana is not named because the catalog has no plain entry for him. The first flag marks a Torah-level duty; the second marks a safeguard around it, which the verse also requires. -/
namespace Talmud.VersesForMarkingGraves
open Catalog

def paragraph19 : List String := ["אביי", "אמר", "מהכא", "(ויקרא", "יט,", "יד)", "ולפני", "עור", "לא", "תתן", "מכשול", "רב", "פפא", "אמר", "(ישעיהו", "נז,", "יד)", "ואמר", "סלו", "סלו", "פנו", "דרך"]
def paragraph20 : List String := ["רב", "חיננא", "אמר", "הרימו", "מכשול", "מדרך", "עמי", "ר'", "יהושע", "בריה", "דרב", "אידי", "אמר", "(שמות", "יח,", "כ)", "והודעת", "להם", "את", "הדרך", "(אשר)", "ילכו", "בה"]
def paragraph21 : List String := ["מר", "זוטרא", "אמר", "(ויקרא", "טו,", "לא)", "והזרתם", "את", "בני", "ישראל", "מטומאתם", "רב", "אשי", "אמר", "(ויקרא", "יח,", "ל)", "ושמרתם", "את", "משמרתי", "עשו", "משמרת", "למשמרתי"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev sourcesCited (byLine : List Nat) : Nat := byLine.foldl (· + ·) 0
abbrev fenceRequired (torahLaw rabbinicFence : Bool) : Bool := torahLaw || rabbinicFence

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rav-pappa» then decide ((words.drop 12).take 1 = ["פפא"]) else
  if p = «rabbi-yehoshua-b-idi» then decide ((words.drop 30).take 1 = ["יהושע"]) else
  if p = «mar-zutra» then decide ((words.drop 46).take 1 = ["זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 57).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehoshua-b-idi» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 5 = ["ולפני", "עור", "לא", "תתן", "מכשול"]) ∧
    (sourcesCited [2, 2, 2] = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehoshua-b-idi» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 65).take 3 = ["עשו", "משמרת", "למשמרתי"]) ∧
    (fenceRequired false f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.VersesForMarkingGraves
