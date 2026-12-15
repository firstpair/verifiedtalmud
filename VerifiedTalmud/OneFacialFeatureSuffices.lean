import VerifiedTalmud.Catalog
/-! 23b:12–13. The flags mark one human feature, all features, and a strict reading. On the plain reading even one feature apart from the ear suffices. Abaye reads it as making every feature except the ear indispensable, following the view that the whole face must be human. -/
namespace Talmud.OneFacialFeatureSuffices
open Catalog

def paragraph12 : List String := ["מיתיבי", "צורת", "פנים", "שאמרו", "אפילו", "פרצוף", "אחד", "מן", "הפרצופין", "חוץ", "מן", "האוזן", "למימרא", "דמחד", "נמי", "סגי"]
def paragraph13 : List String := ["אמר", "אביי", "כי", "תניא", "ההיא", "לעכב", "תניא", "וכמ\"ד", "כל", "צורת", "ואיבעית", "אימא", "לעולם", "כמ\"ד", "מצורת", "ומאי", "אחד", "אחד", "אחד"]

def words : List String := paragraph12 ++ paragraph13
abbrev impureMiscarriage (oneFeature allFeatures strict : Bool) : Bool := if strict then allFeatures else oneFeature || allFeatures
abbrev reader : Person := «abaye»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 8 = ["אפילו", "פרצוף", "אחד", "מן", "הפרצופין", "חוץ", "מן", "האוזן"]) ∧
    (impureMiscarriage true false false = true ∧ impureMiscarriage false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 5 = ["כי", "תניא", "ההיא", "לעכב", "תניא"]) ∧
    (reader = «abaye» ∧ impureMiscarriage true false true = false ∧ impureMiscarriage true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneFacialFeatureSuffices
