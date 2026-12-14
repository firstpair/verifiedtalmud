import VerifiedTalmud.Catalog
/-! 82b:16–17. Both measures are two loaves; they differ only in the kind of loaf. Rav Yehuda reports Rav’s measure. Rav Adda bar Ahava is taken to be the first of that name, the student of Rav, who speaks here beside Rav’s ruling. The first flag marks the proverb that there is always room for dessert. The second marks the view that more bread is eaten at Shabbat meals, which the proverb contradicts. -/
namespace Talmud.TwoMealsAndRoomForDessert
open Catalog

def paragraph16 : List String := ["גמ׳", "וכמה", "מזון", "שתי", "סעודות", "א\"ר", "יהודה", "אמר", "רב", "תרתי", "ריפתא", "איכרייתא", "רב", "אדא", "בר", "אהבה", "אמר", "תרתי", "ריפתא", "נהר", "פפיתא"]
def paragraph17 : List String := ["א\"ל", "רב", "יוסף", "לרב", "יוסף", "בריה", "דרבא", "אבוך", "כמאן", "ס\"ל", "כר'", "מאיר", "ס\"ל", "אנא", "נמי", "כר\"מ", "ס\"ל", "דאי", "כרבי", "יהודה", "קשיא", "הא", "דאמרי", "אינשי", "רווחא", "לבסימא", "שכיח:"]

def words : List String := paragraph16 ++ paragraph17
abbrev loaves (farmers papita : Nat) : Prop := farmers = papita
abbrev followsMeir (proverbHolds shabbatBreadLarger : Bool) := proverbHolds && !shabbatBreadLarger

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 4 = ["יהודה", "אמר", "רב", "תרתי"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "תרתי"]) else
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 12).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 21).take 4 = ["א\"ל", "רב", "יוסף", "לרב"]) else
  if p = «rav-yosef-b-rava» then decide ((words.drop 24).take 4 = ["לרב", "יוסף", "בריה", "דרבא"]) else
  if p = «rava» then decide ((words.drop 26).take 2 = ["בריה", "דרבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 32).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 39).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (r a : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yosef-b-rava» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 3 = ["תרתי", "ריפתא", "איכרייתא"]) ∧
    (r = 2 → a = 2 → loaves r a) := by
  refine ⟨by decide, ?_⟩
  unfold loaves
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yosef-b-rava» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 8 = ["אנא", "נמי", "כר\"מ", "ס\"ל", "דאי", "כרבי", "יהודה", "קשיא"] ∧
     (words.drop 45).take 3 = ["רווחא", "לבסימא", "שכיח:"]) ∧
    (followsMeir true s = !s ∧ followsMeir false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoMealsAndRoomForDessert
