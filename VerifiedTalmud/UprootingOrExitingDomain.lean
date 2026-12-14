import VerifiedTalmud.Catalog
/-! 99a:9. He stands in the private domain and the opening is in the public domain. Following the place of uprooting, the act moves something from the private domain to the public domain. Then the act begins and ends in the public domain and is no transfer. Rava’s dilemma is left unresolved, so the theorem states only what each answer implies. -/
namespace Talmud.UprootingOrExitingDomain
open Catalog

def words : List String := ["בעי", "רבא", "הוא", "ברה\"י", "ופי", "אמה", "ברה\"ר", "מהו", "בתר", "עקירה", "אזלינן", "או", "בתר", "יציאה", "אזלינן", "תיקו:"]

abbrev origin (followUprooting bodyPrivate openingPrivate : Bool) : Bool := if followUprooting then bodyPrivate else openingPrivate
abbrev transfers (fromPrivate toPublic : Bool) : Bool := fromPrivate && toPublic

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["בעי", "רבא", "הוא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["מהו", "בתר", "עקירה", "אזלינן"]) ∧
    (transfers (origin true true false) true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["או", "בתר", "יציאה", "אזלינן", "תיקו:"]) ∧
    (transfers (origin false true false) true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UprootingOrExitingDomain
