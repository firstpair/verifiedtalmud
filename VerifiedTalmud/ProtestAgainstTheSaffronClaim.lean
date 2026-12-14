import VerifiedTalmud.Catalog
/-! 38a:1–2. The first flag marks the full years of possession; the second marks possession that comes with a claim of purchase. The first flag marks a protest by the original owner; the second marks the possessor’s claim. He tells Rav Ashi that an owner who stays silent loses. -/
namespace Talmud.ProtestAgainstTheSaffronClaim
open Catalog

def paragraph1 : List String := ["מתקיף", "לה", "רבא", "ולימא", "ליה", "כורכמא", "דרישקא", "זביני", "לך", "עקור", "כורכמא", "דרישקא", "וזיל", "אלא", "אמר", "רבא", "בבא", "מחמת", "טענה"]
def paragraph2 : List String := ["אמר", "ליה", "מר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי", "ואי", "כורכמא", "דרישקא", "זבין", "ליה", "מאי", "הוי", "ליה", "למעבד", "איבעי", "ליה", "למחויי"]

def words : List String := paragraph1 ++ paragraph2
abbrev holds (yearsComplete withClaim : Bool) : Bool := yearsComplete && withClaim
abbrev ownerLoses (protested possessorClaim : Bool) : Bool := possessorClaim && !protested

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 22).take 1 = ["קשישא"]) else
  if p = «rav-chisda» then decide ((words.drop 25).take 1 = ["חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 27).take 1 = ["אשי"]) else
  false

theorem textualCase (y c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 3 = ["בבא", "מחמת", "טענה"]) ∧
    (holds y c = true ↔ (y = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 37).take 3 = ["איבעי", "ליה", "למחויי"]) ∧
    (ownerLoses p true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProtestAgainstTheSaffronClaim
