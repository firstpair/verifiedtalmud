import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 73b:14–15. The first flag marks owners who became impure and were deferred to the second Pesaḥ, the second any other ground. In that case the offering certainly needs uprooting, as Rabbi Ḥiyya bar Gamda taught. The first flag marks a defect in the animal itself, the second an offering left without owners. The Gemara returns to its first answer: the mishna is Yosef ben Ḥonai’s, for whom an offering without owners is burned at once, like one defective in itself. -/
namespace Talmud.OwnersImpureOrYosefBenHonai
open Catalog

def paragraph14 : List String := ["דאי", "לא", "תימא", "הכי", "נטמאו", "בעלים", "מאי", "איכא", "למימר", "הא", "ודאי", "בעי", "עקירה", "דאמר", "רבי", "חייא", "בר", "גמדא", "נזרקה", "מפי", "חבורה", "כגון", "שהיו", "בעלים", "טמאי", "מת", "ונדחו", "לפסח", "שני"]
def paragraph15 : List String := ["אלא", "מחוורתא", "כדשני", "מעיקרא", "יוסף", "בן", "חונאי", "היא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev needsUprooting (ownersImpure otherwise : Bool) : Bool := ownersImpure || otherwise
abbrev burnNow (bodyDefect ownerless : Bool) : Bool := bodyDefect || ownerless

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-gamda» then decide ((words.drop 14).take 4 = ["רבי", "חייא", "בר", "גמדא"]) else
  if p = «yosef-b-honai» then decide ((words.drop 33).take 3 = ["יוסף", "בן", "חונאי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «yosef-b-honai» = true ∧
     (words.drop 4).take 5 = ["נטמאו", "בעלים", "מאי", "איכא", "למימר"]) ∧
    (needsUprooting true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «yosef-b-honai» = true ∧
     (words.drop 33).take 4 = ["יוסף", "בן", "חונאי", "היא:"]) ∧
    (burnNow b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OwnersImpureOrYosefBenHonai
