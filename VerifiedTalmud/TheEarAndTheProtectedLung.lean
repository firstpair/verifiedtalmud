import VerifiedTalmud.Catalog
/-! 46b:10. Model only the passage’s assessment of the specified dryness. Extreme denotes the further crumbling threshold in the aligned explanation. Restrict the domain to the three appearances in the statement without inferring anything about other findings. -/
namespace Talmud.TheEarAndTheProtectedLung
open Catalog

def words : List String := ["אפילו", "תימא", "רבנן", "גבי", "אוזן", "בכור", "דקא", "שליט", "ביה", "זיקא", "לא", "הדרא", "בריא", "אבל", "ריאה", "דלא", "קא", "שליט", "ביה", "אוירא", "הדרא", "בריא", "ואמר", "רבא", "האי", "ריאה", "דקיימא", "גילדי", "גילדי", "אוכמי", "אוכמי", "חזותא", "חזותא", "כשרה"]

inductive Appearance where | scabs | darkMarks | varied deriving DecidableEq
abbrev reportedFit : List Appearance := [.scabs,.darkMarks,.varied]
abbrev recovers (exposed extreme : Bool) := !exposed && !extreme

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["אוזן", "בכור", "דקא", "שליט", "ביה", "זיקא", "לא", "הדרא", "בריא"] ∧
     (words.drop 14).take 8 = ["ריאה", "דלא", "קא", "שליט", "ביה", "אוירא", "הדרא", "בריא"]) ∧
    (recovers true e = false ∧ recovers false e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Appearance) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 10 = ["האי", "ריאה", "דקיימא", "גילדי", "גילדי", "אוכמי", "אוכמי", "חזותא", "חזותא", "כשרה"]) ∧
    (a ∈ reportedFit) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheEarAndTheProtectedLung
