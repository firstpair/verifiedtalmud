import VerifiedTalmud.Catalog
/-! 50a:14–15. The flags mark the view that the verse speaks of spoils, the presence of a merchant and the presence of a poor man. On the spoils view no merchant remains; Rabbi Yirmeya reads kena’ani as kan ani, “no poor man here”. The flags mark a literal Canaanite and the forefathers’ warning. Abraham warned Isaac and Isaac warned Jacob, so Judah would not marry a Canaanite; Reish Lakish reads “the daughter of a merchant”. -/
namespace Talmud.KenaaniMeansMerchant
open Catalog

def paragraph14 : List String := ["בשלמא", "למ\"ד", "ביזה", "היינו", "דכתיב", "(זכריה", "יד,", "כא)", "ולא", "יהיה", "כנעני", "עוד", "בבית", "ה'", "צבאות", "אלא", "למ\"ד", "הנך", "תרתי", "מאי", "ולא", "יהיה", "כנעני", "א\"ר", "ירמיה", "אין", "כאן", "עני"]
def paragraph15 : List String := ["וכנעני", "מנלן", "דאיקרי", "תגר", "דכתיב", "(בראשית", "לח,", "ב)", "וירא", "שם", "יהודה", "בת", "איש", "כנעני", "מאי", "כנעני", "אילימא", "כנעני", "ממש", "אפשר", "בא", "אברהם", "והזהיר", "את", "יצחק", "בא", "יצחק", "והזהיר", "את", "יעקב", "ויהודה", "אזיל", "ונסיב", "אלא", "אמר", "רבי", "שמעון", "בן", "לקיש", "בת", "גברא", "תגרא", "דכתיב", "(הושע", "יב,", "ח)", "כנען", "בידו", "מאזני", "מרמה", "ואיבעית", "אימא", "מהכא", "(ישעיהו", "כג,", "ח)", "אשר", "סוחריה", "שרים", "כנעניה", "נכבדי", "ארץ:"]

def words : List String := paragraph14 ++ paragraph15
abbrev noKenaani (spoilsView merchant poor : Bool) : Bool := if spoilsView then !merchant else !poor
abbrev wouldMarry (literalCanaanite forefathersWarned : Bool) : Bool := !(literalCanaanite && forefathersWarned)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 24).take 4 = ["ירמיה", "אין", "כאן", "עני"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 62).take 5 = ["אמר", "רבי", "שמעון", "בן", "לקיש"]) else
  if p = «abraham» then decide ((words.drop 48).take 3 = ["בא", "אברהם", "והזהיר"]) else
  if p = «isaac» then decide ((words.drop 51).take 4 = ["את", "יצחק", "בא", "יצחק"]) else
  if p = «jacob» then decide ((words.drop 56).take 3 = ["את", "יעקב", "ויהודה"]) else
  if p = «judah» then decide ((words.drop 58).take 3 = ["ויהודה", "אזיל", "ונסיב"]) else
  false

theorem textualCase (m p : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «judah» = true ∧
     (words.drop 25).take 3 = ["אין", "כאן", "עני"]) ∧
    (noKenaani true false p = true ∧ noKenaani false m false = true ∧ noKenaani false m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «judah» = true ∧
     (words.drop 47).take 6 = ["אפשר", "בא", "אברהם", "והזהיר", "את", "יצחק"]) ∧
    (wouldMarry true true = false ∧ wouldMarry false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.KenaaniMeansMerchant
