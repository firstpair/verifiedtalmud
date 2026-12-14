import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:21. Rav Dimi explains that the relative was accepted as one judge of a court of three; the other judges are counted as the court less the one accepted. The first flag marks that the litigant accepted the relative, the second that the relative is one of three judges, as Rav Dimi explains; the case of a sole relative judge is the second flag false and is not covered by his explanation. -/
namespace Talmud.FatherAsOneOfThreeJudges
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "דימי", "בריה", "דרב", "נחמן", "בריה", "דרב", "יוסף", "כגון", "דקבליה", "עליה", "בחד"]

abbrev otherJudges (court accepted : Nat) : Nat := court - accepted
abbrev bindsLitigant (acceptedHim panelOfThree : Bool) := acceptedHim && panelOfThree

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-b-rav-nahman-b-rav-yosef» then decide ((words.drop 2).take 8 = ["רב", "דימי", "בריה", "דרב", "נחמן", "בריה", "דרב", "יוסף"]) else
  false

theorem textualCase (c a : Nat) :
    (inPassage «rav-dimi-b-rav-nahman-b-rav-yosef» = true ∧
     (words.drop 10).take 4 = ["כגון", "דקבליה", "עליה", "בחד"]) ∧
    (c = 3 → a = 1 → otherJudges c a = 2) := by
  refine ⟨by decide, ?_⟩
  unfold otherJudges
  omega

theorem consequence (p : Bool) :
    (inPassage «rav-dimi-b-rav-nahman-b-rav-yosef» = true ∧
     (words.drop 11).take 3 = ["דקבליה", "עליה", "בחד"]) ∧
    (bindsLitigant true true = true ∧ bindsLitigant true false = false ∧ bindsLitigant false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FatherAsOneOfThreeJudges
