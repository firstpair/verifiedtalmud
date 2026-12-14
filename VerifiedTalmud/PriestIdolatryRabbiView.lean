import VerifiedTalmud.Catalog
/-! 7b:15–16. The first flag takes Rabbi’s view, the second says there was only an unwitting act without a mistaken ruling. Rabbi makes him liable for the unwitting act alone; the Rabbis only where the matter was hidden from him, as with the court. The mishna is Rabbi’s: on his view the priest needs no mistaken ruling, unlike the court, so he is not listed with it. On the Rabbis’ view he would be. -/
namespace Talmud.PriestIdolatryRabbiView
open Catalog

def paragraph15 : List String := ["ואילו", "משיח", "בעבודת", "כוכבים", "לא", "קתני", "מתניתין", "מני", "רבי", "היא"]
def paragraph16 : List String := ["דתניא", "משיח", "בעבודת", "כוכבים", "רבי", "אומר", "בשגגת", "מעשה", "וחכמים", "אומרים", "בהעלם", "דבר", "ושוין", "שבשעירה", "ושוין", "שאין", "מביא", "אשם", "תלוי"]

def words : List String := paragraph15 ++ paragraph16
abbrev priestLiable (rabbiView actOnly : Bool) : Bool := rabbiView || !actOnly
abbrev listedLikeCourt (priestNeedsRuling courtNeedsRuling : Bool) : Bool := priestNeedsRuling == courtNeedsRuling

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 14).take 3 = ["רבי", "אומר", "בשגגת"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 8 = ["רבי", "אומר", "בשגגת", "מעשה", "וחכמים", "אומרים", "בהעלם", "דבר"]) ∧
    (priestLiable true true = true ∧ priestLiable false true = false ∧ priestLiable r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["ואילו", "משיח", "בעבודת", "כוכבים", "לא", "קתני"]) ∧
    (listedLikeCourt (!priestLiable true true) true = false ∧ listedLikeCourt (!priestLiable false true) true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestIdolatryRabbiView
