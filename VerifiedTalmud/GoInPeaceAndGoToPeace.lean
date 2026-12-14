import VerifiedTalmud.Catalog
/-! 29a:2–3. Rabbi Levi bar Ḥayyata: to the dead “go in peace”, to the living “go to peace”. The flags mark leave of the dead and the wording “in peace”. “You shall go to your fathers in peace” is said of death; so “in peace” is right exactly when one takes leave of the dead. -/
namespace Talmud.GoInPeaceAndGoToPeace
open Catalog

def paragraph2 : List String := ["ואמר", "רבי", "לוי", "בר", "חיתא", "הנפטר", "מן", "המת", "לא", "יאמר", "לו", "לך", "לשלום", "אלא", "לך", "בשלום", "הנפטר", "מן", "החי", "לא", "יאמר", "לו", "לך", "בשלום", "אלא", "לך", "לשלום"]
def paragraph3 : List String := ["הנפטר", "מן", "המת", "לא", "יאמר", "לו", "לך", "לשלום", "אלא", "לך", "בשלום", "שנאמר", "(בראשית", "טו,", "טו)", "ואתה", "תבא", "אל", "אבותיך", "בשלום"]

def words : List String := paragraph2 ++ paragraph3
abbrev properFarewell (toDeceased saysInPeace : Bool) : Bool := toDeceased == saysInPeace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi-b-hayyata» then decide ((words.drop 1).take 4 = ["רבי", "לוי", "בר", "חיתא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi-b-hayyata» = true ∧
     (words.drop 5).take 11 = ["הנפטר", "מן", "המת", "לא", "יאמר", "לו", "לך", "לשלום", "אלא", "לך", "בשלום"]) ∧
    (properFarewell true true = true ∧ properFarewell true false = false ∧ properFarewell false true = false ∧ properFarewell false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d s : Bool) :
    (inPassage «rabbi-levi-b-hayyata» = true ∧
     (words.drop 42).take 5 = ["ואתה", "תבא", "אל", "אבותיך", "בשלום"]) ∧
    (properFarewell d s = true ↔ d = s) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.GoInPeaceAndGoToPeace
