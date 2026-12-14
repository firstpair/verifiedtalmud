import VerifiedTalmud.Catalog
/-! 43a:6–7. The mishna lists the boat with a pen and a stable, which are fixed in place. A declaration that the halakha follows Rabban Gamliel is sound only if the matter was disputed. -/
namespace Talmud.BoatLikePenAndStable
open Catalog

def paragraph6 : List String := ["אמר", "רב", "אשי", "מתניתין", "נמי", "דיקא", "דקתני", "ספינה", "דומיא", "דדיר", "וסהר", "מה", "דיר", "וסהר", "דקביעי", "אף", "ספינה", "נמי", "דקביעא"]
def paragraph7 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "הלכתא", "כרבן", "גמליאל", "בספינה", "הלכתא", "מכלל", "דפליגי"]

def words : List String := paragraph6 ++ paragraph7
abbrev fitsTheList (boat fixedInPlace : Bool) := !boat || fixedInPlace
abbrev sound (halakhaDeclared disputed : Bool) := !halakhaDeclared || disputed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אמר", "רב", "אשי", "מתניתין"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 21).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 28).take 2 = ["כרבן", "גמליאל"]) else
  false

theorem textualCase (b f : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 11).take 8 = ["מה", "דיר", "וסהר", "דקביעי", "אף", "ספינה", "נמי", "דקביעא"]) ∧
    (fitsTheList b f = false ↔ (b = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

theorem consequence (h d : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 31).take 3 = ["הלכתא", "מכלל", "דפליגי"]) ∧
    (sound h d = false ↔ (h = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.BoatLikePenAndStable
