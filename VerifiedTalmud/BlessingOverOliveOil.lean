import VerifiedTalmud.Catalog
/-! 35b:22–23. Drinking harms, so only the principal; anointing adds the fifth (a quarter of the principal): 100 and 125. The first flag marks eating it with bread, the second drinking it in anigaron, which Rabba bar Shmuel defines as beet water. Only the latter fits; with bread the bread is primary. -/
namespace Talmud.BlessingOverOliveOil
open Catalog

def paragraph22 : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "שמואל", "וכן", "א\"ר", "יצחק", "א\"ר", "יוחנן", "שמן", "זית", "מברכין", "עליו", "בורא", "פרי", "העץ", "היכי", "דמי", "אילימא", "דקא", "שתי", "ליה", "(משתה)", "אוזוקי", "מזיק", "ליה", "דתניא", "השותה", "שמן", "של", "תרומה", "משלם", "את", "הקרן", "ואינו", "משלם", "את", "החומש", "הסך", "שמן", "של", "תרומה", "משלם", "את", "הקרן", "ומשלם", "את", "החומש"]
def paragraph23 : List String := ["אלא", "דקא", "אכיל", "ליה", "על", "ידי", "פת", "אי", "הכי", "הויא", "ליה", "פת", "עיקר", "והוא", "טפל", "ותנן", "זה", "הכלל", "כל", "שהוא", "עיקר", "ועמו", "טפלה", "מברך", "על", "העיקר", "ופוטר", "את", "הטפלה", "אלא", "דקא", "שתי", "ליה", "ע\"י", "אניגרון", "דאמר", "רבה", "בר", "שמואל", "אניגרון", "מיא", "דסלקא", "אנסיגרון", "מיא"]

def words : List String := paragraph22 ++ paragraph23
abbrev repays (principal : Nat) (anointed : Bool) : Nat := principal + (if anointed then principal / 4 else 0)
abbrev blesses (withBread viaAnigaron : Bool) : Bool := viaAnigaron && !withBread

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 8).take 1 = ["יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  if p = «rabbah-bar-shmuel» then decide ((words.drop 86).take 3 = ["רבה", "בר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 29).take 11 = ["השותה", "שמן", "של", "תרומה", "משלם", "את", "הקרן", "ואינו", "משלם", "את", "החומש"]) ∧
    (repays 100 false = 100 ∧ repays 100 true = 125) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 85).take 7 = ["דאמר", "רבה", "בר", "שמואל", "אניגרון", "מיא", "דסלקא"]) ∧
    (blesses b a = true ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.BlessingOverOliveOil
