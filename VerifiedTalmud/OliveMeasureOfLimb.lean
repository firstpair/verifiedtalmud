import VerifiedTalmud.Catalog
/-! 102a:18–20. Measure the piece and the olive in one unit. Let the limb consist of flesh, sinews and bones adding up to an olive, as Rav Naḥman’s case is applied here. -/
namespace Talmud.OliveMeasureOfLimb
open Catalog

def paragraph18 : List String := ["אמר", "רב", "אבר", "מן", "החי", "צריך", "כזית", "מ\"ט", "אכילה", "כתיבה", "ביה"]
def paragraph19 : List String := ["מתיב", "רב", "עמרם", "אכל", "אבר", "מן", "החי", "ממנה", "אינו", "סופג", "את", "הארבעים", "ואין", "שחיטה", "מטהרתה", "ואי", "סלקא", "דעתך", "בעינן", "כזית", "תיפוק", "ליה", "דקאכל", "כזית"]
def paragraph20 : List String := ["כדאמר", "רב", "נחמן", "במשהו", "בשר", "גידין", "ועצמות", "הכא", "נמי", "במשהו", "בשר", "גידין", "ועצמות"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
def enough (size olive : Nat) := olive ≤ size

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אבר"]) else
  if p = «rav-amram» then decide ((words.drop 13).take 1 = ["עמרם"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 37).take 1 = ["נחמן"]) else
  false

theorem textualCase (size olive extra : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 5 = ["אבר", "מן", "החי", "צריך", "כזית"]) ∧
    (enough size olive → enough (size + extra) olive) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem consequence (f g b o : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 38).take 4 = ["במשהו", "בשר", "גידין", "ועצמות"]) ∧
    (f + g + b = o → 0 < g + b → f < o) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OliveMeasureOfLimb
