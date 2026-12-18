import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IncenseRemainder
open Catalog

/- SOURCE: Menachot 11b:2–3.
MODELING: Use pinches as units. Assume at least two per full handful and no additions. -/

def incenseRemainder (p : Person) (full : Prop) (grains size : Nat) :=
 (p=«rabbi-meir» ∧ full ∧ size≤grains) ∨
 (p=«rabbi-yehudah-b-ilai» ∧ (full ∧ 2≤grains)) ∨ (p=«shimon-bar-yochai» ∧ (full ∧ 1≤grains))

def attribution3 : List String := ["ושלשתן", "מקרא", "אחד", "דרשו", "(ויקרא", "ו,", "ח)", "ואת", "כל", "הלבונה", "אשר", "על", "המנחה", "ר\"מ", "סבר", "עד", "דאיתא", "ללבונה", "דאיקבעה", "בהדי", "מנחה", "מעיקרא", "ורבי", "יהודה", "סבר", "כל", "ואפי'", "חד", "קורט", "את", "לרבות", "קורט", "אחר", "ור\"ש", "את", "לא", "דריש"]
def attribution2 : List String := ["א\"ר", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "ג'", "מחלוקת", "בדבר", "ר\"מ", "סבר", "קומץ", "בתחילה", "וקומץ", "בסוף", "ורבי", "יהודה", "סבר", "קומץ", "בתחילה", "ושני", "קרטין", "בסוף", "ור\"ש", "סבר", "קומץ", "בתחילה", "וקורט", "אחד", "בסוף"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((attribution2.drop 1).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((attribution2.drop 9).take 6 = ["ר\"מ", "סבר", "קומץ", "בתחילה", "וקומץ", "בסוף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution2.drop 15).take 8 = ["ורבי", "יהודה", "סבר", "קומץ", "בתחילה", "ושני", "קרטין", "בסוף"]) else
  if p = «shimon-bar-yochai» then decide ((attribution2.drop 23).take 7 = ["ור\"ש", "סבר", "קומץ", "בתחילה", "וקורט", "אחד", "בסוף"]) else
  false

abbrev sharedReport := attribution3.take 4 = ["ושלשתן", "מקרא", "אחד", "דרשו"]

theorem contrast (full : Prop) (n size : Nat) :
    (sharedReport ∧ participant «rav-yitzhak-b-yosef» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (((incenseRemainder «shimon-bar-yochai» full n size ∧ ¬incenseRemainder «rabbi-yehudah-b-ilai» full n size) ↔ full ∧ n = 1) ∧
    ((incenseRemainder «rabbi-yehudah-b-ilai» full n size ∧ ¬incenseRemainder «rabbi-meir» full n size) ↔ full ∧ 2 ≤ n ∧ n < size)) := by
  refine ⟨by decide, ?_⟩
  have n1 : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  have n2 : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  have n3 : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold incenseRemainder
  grind

theorem intersection (full : Prop) (n size : Nat) (hs : 2 ≤ size) (hn : n ≤ size) :
    (sharedReport ∧ participant «rav-yitzhak-b-yosef» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (((¬incenseRemainder «rabbi-yehudah-b-ilai» full n size ∧ ¬incenseRemainder «shimon-bar-yochai» full n size ∧ ¬incenseRemainder «rabbi-meir» full n size) ↔ ¬full ∨ n = 0) ∧
    ((incenseRemainder «rabbi-yehudah-b-ilai» full n size ∧ incenseRemainder «shimon-bar-yochai» full n size ∧ incenseRemainder «rabbi-meir» full n size) ↔ full ∧ n = size)) := by
  refine ⟨by decide, ?_⟩
  have n1 : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  have n2 : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  have n3 : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold incenseRemainder
  grind

end Talmud.IncenseRemainder
