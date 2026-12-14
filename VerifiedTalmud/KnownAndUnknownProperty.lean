import VerifiedTalmud.Catalog
/-! 78b:10–11. The flags select Rabbi Yoḥanan’s view, land rather than movables, and property that fell to her overseas. Rabbi Yosei son of Rabbi Ḥanina counts land as known and movables as unknown. Rabbi Yoḥanan and the baraita call both kinds known, except property that fell to her overseas while she lives here. -/
namespace Talmud.KnownAndUnknownProperty
open Catalog

def paragraph10 : List String := ["ר\"ש", "חולק", "בין", "נכסים:", "אלו", "הן", "ידועין", "ואלו", "הן", "שאינן", "ידועין", "אמר", "ר'", "יוסי", "ברבי", "חנינא", "ידועין", "מקרקעי", "שאינן", "ידועין", "מטלטלין", "ור'", "יוחנן", "אמר", "אלו", "ואלו", "ידועין", "הן", "ואלו", "הן", "שאינן", "ידועין", "כל", "שיושבת", "כאן", "ונפלו", "לה", "נכסים", "במדינת", "הים"]
def paragraph11 : List String := ["תניא", "נמי", "הכי", "אלו", "הן", "שאינן", "ידועין", "כל", "שיושבת", "כאן", "ונפלו", "לה", "נכסים", "במדינת", "הים:"]

def words : List String := paragraph10 ++ paragraph11
abbrev known (yohanan isLand overseas : Bool) : Bool := if yohanan then !overseas else isLand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 13).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 3 = ["יוחנן", "אמר", "אלו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 5 = ["ידועין", "מקרקעי", "שאינן", "ידועין", "מטלטלין"]) ∧
    (known false true false = true ∧ known false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 43).take 11 = ["אלו", "הן", "שאינן", "ידועין", "כל", "שיושבת", "כאן", "ונפלו", "לה", "נכסים", "במדינת"]) ∧
    (known true false false = true ∧ known true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnownAndUnknownProperty
