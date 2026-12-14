import VerifiedTalmud.Catalog
/-! 53b:4–6. The first flag records that they would fly off and come out again. The period is twelve months, and keeping them invites a mishap; selling to gentiles risks resale to a Jew. Rav, who sent the birds, is not named in the cited words. -/
namespace Talmud.WhyStrangleTheBirds
open Catalog

def paragraph4 : List String := ["אלא", "מאי", "הדר", "ביה", "ליסרינהו", "אלא", "אתריה", "דשמואל", "הוה"]
def paragraph5 : List String := ["למה", "לי", "למיחנקינהו", "לישדינהו", "הכי", "בנהרא", "מפרחן", "וסלקן"]
def paragraph6 : List String := ["ולשהינהו", "שנים", "עשר", "חודש", "אתי", "בהו", "לידי", "תקלה", "וליזבנינהו", "לעובדי", "כוכבים", "אתו", "לזבנינהו", "לישראל"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev months : Nat := 12
abbrev safeOption (fliesOff keptAndForgotten resoldToJew : Bool) := !fliesOff && !keptAndForgotten && !resoldToJew

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 2 = ["אתריה", "דשמואל"]) else
  false

theorem textualCase (k j : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 5 = ["לישדינהו", "הכי", "בנהרא", "מפרחן", "וסלקן"]) ∧
    (safeOption true k j = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases j <;> decide

theorem consequence (k j : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 8 = ["ולשהינהו", "שנים", "עשר", "חודש", "אתי", "בהו", "לידי", "תקלה"]) ∧
    (months = 12 ∧ safeOption false true j = false ∧ safeOption false k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases j <;> decide

end Talmud.WhyStrangleTheBirds
