import VerifiedTalmud.Catalog
/-! 79b:1–2. View 0 is Rabbi Ya’akov, 1 Rabbi Natan; the flag says the giver is healthy now. For Rabbi Ya’akov the giver takes back his property without proof. Rabbi Ya’akov has namesakes and is not linked. If the giver is healthy now, he must prove he was moribund; if he is moribund now, the recipients must prove he was healthy. -/
namespace Talmud.MoribundGiftProof
open Catalog

def paragraph1 : List String := ["מי", "מוציא", "מיד", "מי"]
def paragraph2 : List String := ["הוא", "מוציא", "מידם", "בלא", "ראיה", "והן", "אין", "מוציאים", "מידו", "בלא", "ראיה", "דברי", "ר'", "יעקב", "רבי", "נתן", "אומר", "אם", "בריא", "הוא", "עליו", "להביא", "ראיה", "שהיה", "שכיב", "מרע", "ואם", "שכיב", "מרע", "הוא", "עליהם", "להביא", "ראיה", "שבריא", "היה"]

def words : List String := paragraph1 ++ paragraph2
abbrev giverMustProve (view : Nat) (healthyNow : Bool) : Bool := if view = 0 then false else healthyNow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 18).take 4 = ["רבי", "נתן", "אומר", "אם"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 4 = ["מי", "מוציא", "מיד", "מי"]) ∧
    (giverMustProve 0 h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 21).take 9 = ["אם", "בריא", "הוא", "עליו", "להביא", "ראיה", "שהיה", "שכיב", "מרע"]) ∧
    (giverMustProve 1 true = true ∧ giverMustProve 1 false = false ∧ giverMustProve 1 true ≠ giverMustProve 0 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoribundGiftProof
