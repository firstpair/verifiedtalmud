import VerifiedTalmud.Catalog
/-! 44b:10–11. The first flag says the benefit is taken with a favor, payment or thanks, the second that the bathhouse belongs to an idol. One may benefit from an idol’s bathhouse only without a favor. Rabban Gamliel is taken as rabban-gamliel of Yavne. The answer was not deceptive: Rabban Gamliel used it without a favor, which is permitted even for an idol’s bathhouse. -/
namespace Talmud.NotDeceptionAtTheBathhouse
open Catalog

def paragraph10 : List String := ["אמר", "אביי", "גנובתה", "מהכא", "דקאמר", "ליה", "אני", "לא", "באתי", "בגבולה", "והיא", "באה", "בגבולי", "וכי", "בא", "בגבולה", "מאי", "הוי", "והתנן", "עבודת", "כוכבים", "שיש", "לה", "מרחץ", "או", "גינה", "נהנין", "מהן", "שלא", "בטובה", "ואין", "נהנין", "מהן", "בטובה"]
def paragraph11 : List String := ["ואני", "אומר", "אינה", "גנובה", "שלא", "בטובת", "רבן", "גמליאל", "כבטובת", "אחרים", "דמי"]

def words : List String := paragraph10 ++ paragraph11
abbrev benefitAllowed (withFavor idolBath : Bool) : Bool := !idolBath || !withFavor

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabban-gamliel» then decide ((words.drop 40).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 6).take 7 = ["אני", "לא", "באתי", "בגבולה", "והיא", "באה", "בגבולי"]) ∧
    (benefitAllowed f true = !f ∧ benefitAllowed f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 38).take 7 = ["שלא", "בטובת", "רבן", "גמליאל", "כבטובת", "אחרים", "דמי"]) ∧
    (benefitAllowed false true = true ∧ benefitAllowed true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotDeceptionAtTheBathhouse
