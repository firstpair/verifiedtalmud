import VerifiedTalmud.Catalog
/-! 32a:9–10. Methods: 0 stoning, 1 burning. On Rabbi Shimon’s ranking burning is the more severe, so all receive the more lenient stoning. The numbers count the condemned of each kind. If those to be burned were mixed among the stoned, the stoned are the majority and stoning follows anyway, so the reason given would be superfluous. -/
namespace Talmud.ReversingTheMixedCondemned
open Catalog

def paragraph9 : List String := ["מתני", "ליה", "רב", "יחזקאל", "לרמי", "בריה", "הנשרפים", "בנסקלים", "רבי", "שמעון", "אומר", "ידונו", "בסקילה", "שהשריפה", "חמורה"]
def paragraph10 : List String := ["אמר", "ליה", "רב", "יהודה", "בריה", "אבא", "לא", "תיתנייא", "הכי", "מאי", "איריא", "שריפה", "חמורה", "תיפוק", "לי", "דרובא", "נסקלים", "נינהו", "אלא", "הכי", "איתנייא", "הנסקלים", "בנשרפים"]

def words : List String := paragraph9 ++ paragraph10
abbrev severity (shimon : Bool) (method : Nat) : Nat := if shimon then (if method == 1 then 2 else 1) else (if method == 0 then 2 else 1)
abbrev byMajority (stoned burned : Nat) : Nat := if stoned > burned then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יחזקאל"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 4).take 2 = ["לרמי", "בריה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 4 = ["רבי", "שמעון", "אומר", "ידונו"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 3 = ["רב", "יהודה", "בריה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yechezkel» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 4 = ["ידונו", "בסקילה", "שהשריפה", "חמורה"]) ∧
    (severity true 1 > severity true 0 ∧ severity false 0 > severity false 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yechezkel» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 28).take 5 = ["תיפוק", "לי", "דרובא", "נסקלים", "נינהו"]) ∧
    (byMajority 2 1 = 0 ∧ byMajority 1 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReversingTheMixedCondemned
