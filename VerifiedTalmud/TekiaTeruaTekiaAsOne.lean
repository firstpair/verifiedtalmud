import VerifiedTalmud.Catalog
/-! 10a:7–8. The flag selects Rabbi Yehuda’s view, the number the sets of blasts; the result counts separate units. Rabbi Yehuda learns from “sound a terua” and “they shall blow a terua” that tekia, terua, tekia are one, so three sets are three units, not nine. With the same coding: the Rabbis cite “you shall blow but not sound a terua”; if the three were one, the Torah would be commanding half a mitzva. Rabbi Yehuda answers that the verse is merely a sign. -/
namespace Talmud.TekiaTeruaTekiaAsOne
open Catalog

def paragraph7 : List String := ["מאי", "טעמא", "דר'", "יהודה", "כתיב", "(במדבר", "י,", "ה)", "ותקעתם", "תרועה", "וכתיב", "(במדבר", "י,", "ו)", "תרועה", "יתקעו", "(לכם)", "ש\"מ", "תקיעה", "תרועה", "ותקיעה", "חדא", "היא", "ורבנן", "ההוא", "לפשוטה", "לפניה", "ופשוטה", "לאחריה", "הוא", "דאתא"]
def paragraph8 : List String := ["ורבנן", "מ\"ט", "דכתיב", "(במדבר", "י,", "ז)", "ובהקהיל", "את", "הקהל", "תתקעו", "ולא", "תריעו", "ואי", "ס\"ד", "תקיעה", "תרועה", "ותקיעה", "חדא", "היא", "אמר", "רחמנא", "עביד", "פלגא", "דמצוה", "ורבי", "יהודה", "סימנא", "בעלמא", "הוא"]

def words : List String := paragraph7 ++ paragraph8
abbrev units (yehuda : Bool) (sets : Nat) : Nat := if yehuda then sets else 3 * sets

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 55).take 3 = ["ורבי", "יהודה", "סימנא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 6 = ["תקיעה", "תרועה", "ותקיעה", "חדא", "היא", "ורבנן"]) ∧
    (units true 3 = 3 ∧ units false 3 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 55).take 5 = ["ורבי", "יהודה", "סימנא", "בעלמא", "הוא"]) ∧
    (units false 1 = 3 ∧ units true 1 < units false 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TekiaTeruaTekiaAsOne
