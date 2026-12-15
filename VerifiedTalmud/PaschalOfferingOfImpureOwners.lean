import VerifiedTalmud.Catalog
/-! 73b:5–6. The flags mark that the owners were deferred to the second Pesaḥ and that the case is the ordinary one. Rabbi Ḥiyya bar Gamda: the owners were impure and deferred; then the offering needs uprooting. Same flags. Elsewhere, with no such deferral, no uprooting is needed. -/
namespace Talmud.PaschalOfferingOfImpureOwners
open Catalog

def paragraph5 : List String := ["ולרבי", "חייא", "בר", "גמדא", "דאמר", "נזרקה", "מפי", "חבורה", "ואמרי", "כגון", "שהיו", "בעלים", "טמאי", "מתים", "ונדחין", "לפסח", "שני"]
def paragraph6 : List String := ["האי", "הוא", "דבעי", "עקירה", "הא", "בעלמא", "לא", "בעי", "עקירה", "מאי", "איכא", "למימר"]

def words : List String := paragraph5 ++ paragraph6
abbrev needsUprooting (ownersDeferred ordinary : Bool) : Bool := ownersDeferred || !ordinary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-gamda» then decide ((words.drop 1).take 3 = ["חייא", "בר", "גמדא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     (words.drop 5).take 3 = ["נזרקה", "מפי", "חבורה"]) ∧
    (needsUprooting true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     (words.drop 21).take 5 = ["הא", "בעלמא", "לא", "בעי", "עקירה"]) ∧
    (needsUprooting false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PaschalOfferingOfImpureOwners
