import VerifiedTalmud.Catalog
/-! 109b:5. In the discussion including Rav Yosef and Ulla, the argument for Rav Pappi appeals to three stalks containing three stems. Counting three stems in total differs from requiring three on each stalk. If each of the three stalks contributes at least one stem, the reported total forces one on each. The distribution depends on that extra premise. -/
namespace Talmud.StalksAndStemsOfHyssop
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "יוסף", "אזוב", "אברתה", "בר", "המג", "איזביון", "אברתה", "בר", "הינג", "עולא", "אמר", "מרוא", "חיורא", "עולא", "איקלע", "לבי", "רב", "שמואל", "בר", "יהודה", "אייתו", "לקמיה", "מרוא", "חיורא", "אמר", "היינו", "אזוב", "דכתיב", "באורייתא", "רב", "פפי", "אמר", "שומשוק", "א\"ר", "ירמיה", "מדיפתי", "כוותיה", "דרב", "פפי", "מסתברא", "דתנן", "מצות", "אזוב", "שלשה", "קלחין", "ובהן", "שלשה", "גבעולין", "ושומשוק", "הוא", "דמשתכחא", "הכי", "למאי", "אכלי", "ליה", "לקוקאיני", "במאי", "אכלי", "ליה", "בשבע", "תמרי", "אוכמתא", "ממאי", "הויא", "מקימחא", "דשערי", "(במנא)", "דחליף", "עליה", "ארבעין", "יומין:"]

def specimen (stalks stems : Nat) := stalks = 3 ∧ stems = 3

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 32).take 2 = ["רב", "פפי"]) else
  if p = «ulla» then decide ((words.drop 12).take 1 = ["עולא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s t : Nat) :
    (inPassage «rav-pappi» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 32).take 4 = ["רב", "פפי", "אמר", "שומשוק"] ∧
     (words.drop 44).take 7 = ["מצות", "אזוב", "שלשה", "קלחין", "ובהן", "שלשה", "גבעולין"]) ∧
    (specimen s t → t = s ∧ 3*s-t = 6) := by
  refine ⟨by decide, ?_⟩
  unfold specimen
  omega

theorem consequence (x y z : Nat) :
    (inPassage «rav-pappi» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 46).take 5 = ["שלשה", "קלחין", "ובהן", "שלשה", "גבעולין"] ∧
     (words.drop 51).take 4 = ["ושומשוק", "הוא", "דמשתכחא", "הכי"]) ∧
    (0 < x → 0 < y → 0 < z → x+y+z = 3 → x = 1 ∧ y = 1 ∧ z = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StalksAndStemsOfHyssop
