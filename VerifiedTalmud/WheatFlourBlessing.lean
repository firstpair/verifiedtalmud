import VerifiedTalmud.Catalog
/-! 36a:5–6. The first flag marks that the produce was changed. The second marks that it still stands in its original status. Olive oil is the precedent: changed, yet still in its status. Rabbi Yitzḥak, who transmits Rabbi Yoḥanan’s ruling, is not identified. -/
namespace Talmud.WheatFlourBlessing
open Catalog

def paragraph5 : List String := ["קמחא", "דחיטי", "רב", "יהודה", "אמר", "בורא", "פרי", "האדמה", "ורב", "נחמן", "אמר", "שהכל", "נהיה", "בדברו"]
def paragraph6 : List String := ["א\"ל", "רבא", "לרב", "נחמן", "לא", "תפלוג", "עליה", "דרב", "יהודה", "דר'", "יוחנן", "ושמואל", "קיימי", "כוותיה", "דאמר", "רב", "יהודה", "אמר", "שמואל", "וכן", "א\"ר", "יצחק", "א\"ר", "יוחנן", "שמן", "זית", "מברכין", "עליו", "בורא", "פרי", "העץ", "אלמא", "אע\"ג", "דאשתני", "במלתיה", "קאי", "ה\"נ", "אע\"ג", "דאשתני", "במלתיה", "קאי"]

def words : List String := paragraph5 ++ paragraph6
abbrev earthBlessing (changed standsAsItWas : Bool) := !changed || standsAsItWas

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 2 = ["ורב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 25).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["קמחא", "דחיטי", "רב", "יהודה", "אמר", "בורא", "פרי", "האדמה"]) ∧
    (earthBlessing c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 3 = ["דאשתני", "במלתיה", "קאי"]) ∧
    (earthBlessing c s = false ↔ c = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.WheatFlourBlessing
