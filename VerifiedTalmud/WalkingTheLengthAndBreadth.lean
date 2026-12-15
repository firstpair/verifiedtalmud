import VerifiedTalmud.Catalog
/-! 100a:6–7. The flags mark walking the field, an act of possession, and following Rabbi Eliezer (ben Hyrcanus). For him walking its length and breadth acquires; the Rabbis require an act of possession. Reason 0: the walk was an act of acquisition; reason 1: God’s love of Abraham, to ease his descendants’ conquest. Rabbi Elazar (the Amora Rabbi Elazar ben Pedat) gives Rabbi Eliezer’s source in God’s words to Abraham; the Rabbis read it as love. -/
namespace Talmud.WalkingTheLengthAndBreadth
open Catalog

def paragraph6 : List String := ["ור'", "אליעזר", "רבים", "במאי", "קנו", "ליה", "בהילוכא", "דתניא", "הלך", "בה", "לארכה", "ולרחבה", "קנה", "מקום", "הילוכו", "דברי", "ר'", "אליעזר", "וחכמים", "אומרים", "אין", "הילוך", "מועיל", "כלום", "עד", "שיחזיק"]
def paragraph7 : List String := ["אמר", "ר'", "אלעזר", "מ\"ט", "דר'", "אליעזר", "דכתיב", "(בראשית", "יג,", "יז)", "קום", "התהלך", "בארץ", "לארכה", "ולרחבה", "כי", "לך", "אתננה", "ורבנן", "התם", "משום", "חביבותא", "דאברהם", "הוא", "דקאמר", "ליה", "הכי", "כדי", "שיהא", "נוח", "לכבוש", "לפני", "בניו"]

def words : List String := paragraph6 ++ paragraph7
abbrev acquires (walked tookPossession eliezer : Bool) : Bool := tookPossession || (eliezer && walked)
abbrev verseReason (eliezer : Bool) : Nat := if eliezer then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 28).take 1 = ["אלעזר"]) else
  if p = «abraham» then decide ((words.drop 48).take 1 = ["דאברהם"]) else
  false

theorem textualCase (w e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 12).take 3 = ["קנה", "מקום", "הילוכו"]) ∧
    (acquires true false true = true ∧ acquires true false false = false ∧ acquires w true e = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 36).take 5 = ["קום", "התהלך", "בארץ", "לארכה", "ולרחבה"]) ∧
    (verseReason true = 0 ∧ verseReason false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WalkingTheLengthAndBreadth
