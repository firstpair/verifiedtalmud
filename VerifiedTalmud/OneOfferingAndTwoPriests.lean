import VerifiedTalmud.Catalog
/-! 60a:3–5. Count the stated oil and frankincense acts on the offering itself. Switching priests between the two does not affect how many acts the pair describes. Read “upon it” as requiring application to the substance of the offering. The fact of a vessel resting on a vessel cannot supply that condition by itself. -/
namespace Talmud.OneOfferingAndTwoPriests
open Catalog

def paragraph3 : List String := ["נתן", "שמן", "על", "שיריה", "ת\"ר", "(ויקרא", "ה,", "יא)", "לא", "ישים", "עליה", "שמן", "ולא", "יתן", "יכול", "בשני", "כהנים"]
def paragraph4 : List String := ["תלמוד", "לומר", "עליה", "בגופה", "של", "מנחה", "הכתוב", "מדבר", "ולא", "בכהן"]
def paragraph5 : List String := ["יכול", "לא", "יתן", "כלי", "על", "גבי", "כלי", "ואם", "נתן", "פסל", "תלמוד", "לומר", "עליה", "בגופה", "של", "מנחה", "הכתוב", "מדבר:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def counts (oil incense : Bool) (_samePriest : Bool) :=
  oil.toNat + incense.toNat
def uponIt (appliedOnlyToContainer oilAdded : Bool) := oilAdded && !appliedOnlyToContainer

theorem textualCase (o i : Bool) :
    ((words.drop 8).take 6 = ["לא", "ישים", "עליה", "שמן", "ולא", "יתן"] ∧
     (words.drop 14).take 3 = ["יכול", "בשני", "כהנים"] ∧
     (words.drop 25).take 2 = ["ולא", "בכהן"]) ∧
    (counts o i false = counts o i true ∧ (counts o i true = 2 ↔ o = true ∧ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases i <;> decide

theorem consequence (b v : Bool) :
    ((words.drop 30).take 4 = ["כלי", "על", "גבי", "כלי"] ∧
     (words.drop 40).take 5 = ["בגופה", "של", "מנחה", "הכתוב", "מדבר:"]) ∧
    (uponIt b v = true ↔ b = false ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases v <;> decide

end Talmud.OneOfferingAndTwoPriests
