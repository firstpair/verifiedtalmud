import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 50b:2–3. A true flag stands for the first identification and a false flag for Rabbi Yishmael’s. Measure positions downward. A point p is from the narrow place n downward when n ≤ p. -/
namespace Talmud.InnerRumenIdentified
open Catalog

def paragraph2 : List String := ["הכרס", "הפנימי:", "אמר", "רב", "יהודה", "אמר", "רב", "העיד", "נתן", "בר", "שילא", "ריש", "טבחיא", "דצפורי", "לפני", "רבי", "משום", "רבי", "נתן", "אי", "זו", "היא", "כרס", "הפנימי", "סניא", "דיבי", "וכן", "אמר", "רבי", "יהושע", "בן", "קרחה", "סניא", "דיבי", "רבי", "ישמעאל", "אמר", "איסתומכא", "דכרסא"]
def paragraph3 : List String := ["רב", "אסי", "אמר", "רבי", "יוחנן", "מקום", "צר", "יש", "בכרס", "ואיני", "יודע", "איזהו", "אמר", "רב", "נחמן", "בר", "יצחק", "נפל", "כרסא", "בבירא", "אמר", "רב", "אחא", "בר", "רב", "עוא", "אמר", "רב", "אסי", "מן", "המיצר", "ולמטה"]

def words : List String := paragraph2 ++ paragraph3
abbrev sameSpot (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 6).take 2 = ["רב", "העיד"]) else
  if p = «rabi» then decide ((words.drop 14).take 2 = ["לפני", "רבי"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 16).take 3 = ["משום", "רבי", "נתן"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 29).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 35).take 1 = ["ישמעאל"]) else
  if p = «rabbi-assi» then decide ((words.drop 39).take 5 = ["רב", "אסי", "אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 43).take 1 = ["יוחנן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 53).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rav-aha-b-avya» then decide ((words.drop 61).take 4 = ["אחא", "בר", "רב", "עוא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-aha-b-avya» = true ∧
     (words.drop 24).take 2 = ["סניא", "דיבי"] ∧
     (words.drop 37).take 2 = ["איסתומכא", "דכרסא"]) ∧
    (sameSpot true false = false ∧ (sameSpot a b = true ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n p q : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-aha-b-avya» = true ∧
     (words.drop 68).take 3 = ["מן", "המיצר", "ולמטה"]) ∧
    (n ≤ p → q < n → q ≠ p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.InnerRumenIdentified
