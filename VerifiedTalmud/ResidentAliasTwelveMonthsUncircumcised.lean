import VerifiedTalmud.Catalog
/-! 65a:1–2. Rav Yosef cites the baraita: one who accepted before three ḥaverim not to worship idols; w is the number of ḥaverim before whom he accepted it. Rabba bar bar Ḥana said in Rabbi Yoḥanan’s name that a resident alien who undertook circumcision and let twelve months pass without it is like a gentile heretic; the answer limits this to one who undertook it. -/
namespace Talmud.ResidentAliasTwelveMonthsUncircumcised
open Catalog

def paragraph1 : List String := ["לאבידרנא", "ביום", "אידם", "אמר", "ידענא", "ביה", "דלא", "פלח", "לעבודת", "כוכבים", "א\"ל", "רב", "יוסף", "והתניא", "איזהו", "גר", "תושב", "כל", "שקיבל", "עליו", "בפני", "ג'", "חברים", "שלא", "לעבוד", "עבודת", "כוכבים", "כי", "תניא", "ההיא", "להחיותו"]
def paragraph2 : List String := ["והאמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "גר", "תושב", "שעברו", "עליו", "י\"ב", "חדש", "ולא", "מל", "הרי", "הוא", "כמין", "שבעובדי", "כוכבים", "התם", "כגון", "שקיבל", "עליו", "למול", "ולא", "מל"]

def words : List String := paragraph1 ++ paragraph2
abbrev witnesses : Nat := 3
abbrev graceMonths : Nat := 12
abbrev likeHeretic (months : Nat) (undertookCircumcision : Bool) : Bool := undertookCircumcision && decide (months ≥ graceMonths)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 2 = ["רב", "יוסף"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 32).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 1 = ["יוחנן"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 3 = ["שקיבל", "עליו", "בפני"]) ∧
    (w = witnesses → w > 2) := by
  refine ⟨by decide, ?_⟩
  unfold witnesses
  omega

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 8 = ["גר", "תושב", "שעברו", "עליו", "י\"ב", "חדש", "ולא", "מל"]) ∧
    (likeHeretic 12 true = true ∧ likeHeretic 11 true = false ∧ likeHeretic 12 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResidentAliasTwelveMonthsUncircumcised
