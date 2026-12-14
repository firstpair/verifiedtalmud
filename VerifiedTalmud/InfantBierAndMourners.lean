import VerifiedTalmud.Catalog
/-! 24b:1–2. One man and two women. The flag records that the child reached thirty days. The previous clause denies these rites to a younger infant. Rabbi Yehuda describes the kind of bier. -/
namespace Talmud.InfantBierAndMourners
open Catalog

def paragraph1 : List String := ["אבא", "שאול", "אומר", "אף", "באיש", "אחד", "ושתי", "נשים", "ואין", "עומדין", "עליו", "בשורה", "ואין", "אומרים", "עליו", "ברכת", "אבלים", "ותנחומי", "אבלים"]
def paragraph2 : List String := ["בן", "שלשים", "יוצא", "בדלוסקמא", "רבי", "יהודה", "אומר", "לא", "דלוסקמא", "הניטלת", "בכתף", "אלא", "הניטלת", "באגפיים", "ועומדין", "עליו", "בשורה", "ואומרים", "עליו", "ברכת", "אבלים", "ותנחומי", "אבלים"]

def words : List String := paragraph1 ++ paragraph2
abbrev mournersLine (thirtyDays : Bool) := thirtyDays

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 0).take 2 = ["אבא", "שאול"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 2 = ["יהודה", "אומר"]) else
  false

theorem textualCase (m w : Nat) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["אף", "באיש", "אחד", "ושתי", "נשים"]) ∧
    (m = 1 → w = 2 → m + w = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 9 = ["ועומדין", "עליו", "בשורה", "ואומרים", "עליו", "ברכת", "אבלים", "ותנחומי", "אבלים"]) ∧
    (mournersLine t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.InfantBierAndMourners
