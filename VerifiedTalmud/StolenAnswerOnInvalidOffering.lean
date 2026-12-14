import VerifiedTalmud.Catalog
/-! 7b:3–5. The flags mark that the offering is invalid and that the two were slaughtered together. On the objection the invalid offering saves nothing either way. Rabbi Yoḥanan then challenges Resh Lakish. -/
namespace Talmud.StolenAnswerOnInvalidOffering
open Catalog

def paragraph3 : List String := ["אמר", "ריש", "לקיש", "משום", "רב", "אושעיא", "תשובה", "גנובה", "השיבו", "רבי", "עקיבא", "לאותו", "תלמיד", "בבת", "אחת", "אין", "בזה", "אחר", "זה", "לא"]
def paragraph4 : List String := ["דכיון", "דפסול", "הוא", "מה", "לי", "בבת", "אחת", "מה", "לי", "בזה", "אחר", "זה"]
def paragraph5 : List String := ["א\"ל", "רבי", "יוחנן", "לריש", "לקיש", "ואתה", "אי", "אתה", "אומר", "כן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev saves (invalid together : Bool) := !invalid || together
abbrev savesPlain (invalid together : Bool) := !invalid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 5).take 1 = ["אושעיא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 9).take 2 = ["רבי", "עקיבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 3 = ["יוחנן", "לריש", "לקיש"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 7 = ["בבת", "אחת", "אין", "בזה", "אחר", "זה", "לא"]) ∧
    (saves true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 9 = ["מה", "לי", "בבת", "אחת", "מה", "לי", "בזה", "אחר", "זה"]) ∧
    (savesPlain true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.StolenAnswerOnInvalidOffering
