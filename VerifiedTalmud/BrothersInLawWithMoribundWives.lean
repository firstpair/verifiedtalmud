import VerifiedTalmud.Catalog
/-! 33a:1–2. The flags mark that the second pair is available and that it is fit. The objection: if a fit second pair stands ready, the denial caused no loss. The flags mark that the witnesses are related through their wives and that the wives are moribund. Most moribund die, but they have not died yet, so the relationship still disqualifies. Plain רבינא is taken as Ravina I, Rav Ashi’s colleague. -/
namespace Talmud.BrothersInLawWithMoribundWives
open Catalog

def paragraph1 : List String := ["הא", "קיימא", "שניה"]
def paragraph2 : List String := ["אמר", "רבינא", "הכא", "במאי", "עסקינן", "כגון", "שהיתה", "שניה", "בשעת", "כפירת", "ראשונה", "קרובין", "בנשותיהן", "ונשותיהן", "גוססות", "מהו", "דתימא", "רוב", "גוססים", "למיתה", "קמ\"ל", "(השתא", "מיהא", "לא", "שכיב):"]

def words : List String := paragraph1 ++ paragraph2
abbrev causedLoss (secondAvailable secondFit : Bool) : Bool := !(secondAvailable && secondFit)
abbrev fitTogether (relatedByWives wivesDying : Bool) : Bool := !relatedByWives

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 3).take 3 = ["אמר", "רבינא", "הכא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 3 = ["הא", "קיימא", "שניה"]) ∧
    (causedLoss true true = false ∧ causedLoss a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 18).take 5 = ["מהו", "דתימא", "רוב", "גוססים", "למיתה"]) ∧
    (fitTogether true d = false ∧ fitTogether false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BrothersInLawWithMoribundWives
