import VerifiedTalmud.Catalog
/-! 24b:17. The terms burnt, black and full of marrow reproduce the reported observations in order. This is a textual classification. The descriptions recur in order despite the change in categories. No physiological inference is assumed. -/
namespace Talmud.TheParallelObservationsOfAbbaShaul
open Catalog

def words : List String := ["תניא", "אבא", "שאול", "אומר", "קובר", "מתים", "הייתי", "והייתי", "מסתכל", "בעצמות", "של", "מתים", "השותה", "יין", "חי", "עצמותיו", "שרופין", "מזוג", "עצמותיו", "סכויין", "כראוי", "עצמותיו", "משוחין", "וכל", "מי", "ששתייתו", "מרובה", "מאכילתו", "עצמותיו", "שרופין", "אכילתו", "מרובה", "משתייתו", "עצמותיו", "סכויין", "כראוי", "עצמותיו", "משוחין"]

abbrev wine444 := [("undiluted","burnt"),("diluted","black"),("appropriate","full")]
abbrev diet444 := [("more drink","burnt"),("more food","black"),("balanced","full")]

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 1).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 1).take 6 = ["אבא", "שאול", "אומר", "קובר", "מתים", "הייתי"] ∧
     (words.drop 12).take 11 = ["השותה", "יין", "חי", "עצמותיו", "שרופין", "מזוג", "עצמותיו", "סכויין", "כראוי", "עצמותיו", "משוחין"]) ∧
    (wine444.map Prod.snd = ["burnt","black","full"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 23).take 7 = ["וכל", "מי", "ששתייתו", "מרובה", "מאכילתו", "עצמותיו", "שרופין"] ∧
     (words.drop 30).take 8 = ["אכילתו", "מרובה", "משתייתו", "עצמותיו", "סכויין", "כראוי", "עצמותיו", "משוחין"]) ∧
    (diet444.map Prod.snd = wine444.map Prod.snd ∧ diet444.map Prod.fst ≠ wine444.map Prod.fst) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheParallelObservationsOfAbbaShaul
