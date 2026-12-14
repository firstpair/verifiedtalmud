import VerifiedTalmud.Catalog
/-! 21b:11–12. The bed gives no permanence and is susceptible to impurity; the first flag selects the reason. Iron spits fixed in the ground give permanence but are susceptible to impurity. The text does not say which sage holds which reason. -/
namespace Talmud.SukkaOnBedLegs
open Catalog

def paragraph11 : List String := ["גמ׳", "מ\"ט", "דר'", "יהודה", "פליגי", "בה", "רבי", "זירא", "ורבי", "אבא", "בר", "ממל", "חד", "אמר", "מפני", "שאין", "לה", "קבע", "וחד", "אמר", "מפני", "שמעמידה", "בדבר", "המקבל", "טומאה"]
def paragraph12 : List String := ["מאי", "בינייהו", "כגון", "שנעץ", "שפודין", "של", "ברזל", "וסיכך", "עליהם", "למאן", "דאמר", "לפי", "שאין", "לה", "קבע", "הרי", "יש", "לה", "קבע", "ומאן", "דאמר", "מפני", "שמעמידה", "בדבר", "המקבל", "טומאה", "הרי", "מעמידה", "בדבר", "המקבל", "טומאה"]

def words : List String := paragraph11 ++ paragraph12
abbrev unfit (reasonIsPermanence hasPermanence supportSusceptible : Bool) := if reasonIsPermanence then !hasPermanence else supportSusceptible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["יהודה", "פליגי"]) else
  if p = «rav-zera» then decide ((words.drop 6).take 2 = ["רבי", "זירא"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 9).take 3 = ["אבא", "בר", "ממל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 12).take 13 = ["חד", "אמר", "מפני", "שאין", "לה", "קבע", "וחד", "אמר", "מפני", "שמעמידה", "בדבר", "המקבל", "טומאה"]) ∧
    (unfit r false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 27).take 7 = ["כגון", "שנעץ", "שפודין", "של", "ברזל", "וסיכך", "עליהם"]) ∧
    (unfit r true true = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SukkaOnBedLegs
