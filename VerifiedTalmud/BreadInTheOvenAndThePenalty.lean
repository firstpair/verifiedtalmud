import VerifiedTalmud.Catalog
/-! 3b:9–11. The flags mark that the dilemma is resolved from the case of the hand, and that the bread is removed before liability for a sin offering. If resolved from the hand, removal is not permitted. The flags mark that the hand was extended intentionally and that the Sages penalize the unwitting too. On this answer only the intentional is penalized. -/
namespace Talmud.BreadInTheOvenAndThePenalty
open Catalog

def paragraph9 : List String := ["ומדלא", "קא", "משנינן", "הכי", "תפשוט", "דרב", "ביבי", "בר", "אביי", "דבעי", "רב", "ביבי", "בר", "אביי", "הדביק", "פת", "בתנור", "התירו", "לו", "לרדותה", "קודם", "שיבא", "לידי", "חיוב", "חטאת", "או", "לא", "התירו"]
def paragraph10 : List String := ["תפשוט", "דלא", "התירו", "הא", "לא", "קשיא", "ותפשוט"]
def paragraph11 : List String := ["ואיבעית", "אימא", "לעולם", "לא", "תפשוט", "ולא", "קשיא", "כאן", "בשוגג", "כאן", "במזיד", "בשוגג", "לא", "קנסוה", "רבנן", "במזיד", "קנסוה", "רבנן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev mayRemove (resolvedFromHand beforeLiability : Bool) : Bool := !resolvedFromHand && beforeLiability
abbrev penalized (intentional penalizeUnwitting : Bool) : Bool := intentional || penalizeUnwitting

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 9).take 5 = ["דבעי", "רב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 28).take 3 = ["תפשוט", "דלא", "התירו"]) ∧
    (mayRemove true b = false ∧ mayRemove false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 46).take 7 = ["בשוגג", "לא", "קנסוה", "רבנן", "במזיד", "קנסוה", "רבנן"]) ∧
    (penalized true p = true ∧ penalized false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BreadInTheOvenAndThePenalty
