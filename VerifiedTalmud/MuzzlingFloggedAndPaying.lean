import VerifiedTalmud.Catalog
/-! 91a:4–6. The first flag follows Rabbi Meir, who holds that one may be flogged and pay; the second records that the liabilities arise at different moments. The duty to feed the cow begins when he pulls it to rent it, but lashes come only at the muzzling, so the two penalties do not coincide. -/
namespace Talmud.MuzzlingFloggedAndPaying
open Catalog

def paragraph4 : List String := ["ת\"ר", "החוסם", "את", "הפרה", "ודש", "בה", "לוקה", "ומשלם", "ד'", "קבין", "לפרה", "וג'", "קבין", "לחמור", "והא", "אינו", "לוקה", "ומת", "ואינו", "לוקה", "ומשלם", "אמר", "אביי", "הא", "מני", "ר\"מ", "היא", "דאמר", "לוקה", "ומשלם"]
def paragraph5 : List String := ["רבא", "אמר", "אתנן", "אסרה", "תורה", "ואפילו", "בא", "על", "אמו"]
def paragraph6 : List String := ["רב", "פפא", "אמר", "משעת", "משיכה", "איחייב", "לה", "במזונותיה", "ומילקא", "לא", "לקי", "עד", "שעת", "חסימה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev bothPenalties (meirView separateMoments : Bool) := meirView || separateMoments

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 21).take 3 = ["אמר", "אביי", "הא"]) else
  if p = «rava» then decide ((words.drop 30).take 3 = ["רבא", "אמר", "אתנן"]) else
  if p = «rav-pappa» then decide ((words.drop 39).take 3 = ["רב", "פפא", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 27).take 3 = ["דאמר", "לוקה", "ומשלם"]) ∧
    (bothPenalties true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 47).take 6 = ["ומילקא", "לא", "לקי", "עד", "שעת", "חסימה"]) ∧
    (bothPenalties false true = true ∧ bothPenalties false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MuzzlingFloggedAndPaying
