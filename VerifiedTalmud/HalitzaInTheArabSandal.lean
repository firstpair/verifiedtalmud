import VerifiedTalmud.Catalog
/-! 102a:12–14. The first flag marks a soft leather shoe, the second a sandal. The rabbinic decree concerns a torn soft shoe or a half shoe; a sandal, with its hard sole, is not affected. The first flag marks that Rav saw his beloved uncle (Rabbi Ḥiyya, not named in this paragraph and not linked) perform ḥalitza with a laced sandal, the second a laced sandal. Without that precedent Rav would use only the tight Arab sandal. -/
namespace Talmud.HalitzaInTheArabSandal
open Catalog

def paragraph12 : List String := ["גזירה", "משום", "מנעל", "מרופט"]
def paragraph13 : List String := ["אי", "נמי", "משום", "חצי", "מנעל"]
def paragraph14 : List String := ["אמר", "רב", "אי", "לאו", "דחמיתיה", "לחביבי", "דחלץ", "בסנדל", "דאית", "לה", "שינצין", "אנא", "לא", "הואי", "חליצנא", "אלא", "בסנדלא", "דטייעא", "דמיהדק", "טפי", "והאי", "דידן", "אע\"ג", "דאית", "ביה", "חומרתא", "קטרינן", "ביה", "מיתנא", "כי", "היכי", "דתהוי", "חליצתה", "מעלייתא:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev decreeAgainst (softShoe sandal : Bool) := softShoe && !sandal
abbrev ravUses (sawUncle lacedSandal : Bool) := !lacedSandal || sawUncle

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 5 = ["אי", "נמי", "משום", "חצי", "מנעל"]) ∧
    (decreeAgainst true false = true ∧ decreeAgainst s true = false ∧ decreeAgainst false t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 9 = ["אי", "לאו", "דחמיתיה", "לחביבי", "דחלץ", "בסנדל", "דאית", "לה", "שינצין"]) ∧
    (ravUses false true = false ∧ ravUses true true = true ∧ ravUses s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HalitzaInTheArabSandal
