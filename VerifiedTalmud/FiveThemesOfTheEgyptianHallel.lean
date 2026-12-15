import VerifiedTalmud.Catalog
/-! 118a:14–16. Three of the past (the exodus, the splitting of the sea, the giving of the Torah) and two of the future (the resurrection and the pangs of the Messiah): five. The first flag marks the subjugation by the kingdoms, the second the war of Gog and Magog, the reading in the second version. Either way the verse speaks of the pangs of the Messiah. -/
namespace Talmud.FiveThemesOfTheEgyptianHallel
open Catalog

def paragraph14 : List String := ["וכי", "מאחר", "דאיכא", "הלל", "הגדול", "אנן", "מ\"ט", "אמרינן", "האי", "משום", "שיש", "בו", "ה'", "דברים", "הללו", "יציאת", "מצרים", "וקריעת", "ים", "סוף", "ומתן", "תורה", "ותחיית", "המתים", "וחבלו", "של", "משיח"]
def paragraph15 : List String := ["יציאת", "מצרים", "דכתי'", "(תהלים", "קיד,", "א)", "בצאת", "ישראל", "ממצרים", "וקריעת", "ים", "סוף", "דכתיב", "(תהלים", "קיד,", "ג)", "הים", "ראה", "וינוס", "מתן", "תורה", "דכתי'", "(תהלים", "קיד,", "ד)", "ההרים", "רקדו", "כאילים", "תחיית", "המתים", "דכתיב", "(תהלים", "קטז,", "ט)", "אתהלך", "לפני", "ה'"]
def paragraph16 : List String := ["חבלו", "של", "משיח", "דכתיב", "(תהלים", "קטו,", "א)", "לא", "לנו", "ה'", "לא", "לנו", "וא\"ר", "יוחנן", "לא", "לנו", "ה'", "לא", "לנו", "זו", "שעבוד", "מלכיות", "איכא", "דאמרי", "אמר", "רבי", "יוחנן", "לא", "לנו", "ה'", "לא", "לנו", "זו", "מלחמת", "גוג", "ומגוג"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev themes (past future : Nat) : Nat := past + future
abbrev notToUs (subjugation gogWar : Bool) : Bool := subjugation || gogWar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 89).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 12 = ["יציאת", "מצרים", "וקריעת", "ים", "סוף", "ומתן", "תורה", "ותחיית", "המתים", "וחבלו", "של", "משיח"]) ∧
    (n = themes 3 2 → n = 5) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 83).take 3 = ["זו", "שעבוד", "מלכיות"]) ∧
    (notToUs true g = true ∧ notToUs false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FiveThemesOfTheEgyptianHallel
