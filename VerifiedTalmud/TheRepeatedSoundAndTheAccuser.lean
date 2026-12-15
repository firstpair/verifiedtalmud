import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16b:1–2. Read the final three words as the stated purpose of repetition. Preserve the negative wording and the form of the name without the article. This compares the two explanations in the text. -/
namespace Talmud.TheRepeatedSoundAndTheAccuser
open Catalog

def paragraph1 : List String := ["ותוקעין", "ומריעין", "כשהן", "עומדין", "כדי", "לערבב", "השטן"]
def paragraph2 : List String := ["וא\"ר", "יצחק", "כל", "שנה", "שאין", "תוקעין", "לה", "בתחלתה", "מריעין", "לה", "בסופה", "מ\"ט", "דלא", "איערבב", "שטן"]

def words : List String := paragraph1 ++ paragraph2
abbrev purpose := paragraph1.drop 4
abbrev reason := paragraph2.drop 12

def inPassage (p : Person) : Bool :=
  if p = «satan» then decide ((words.drop 6).take 1 = ["השטן"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 7).take 2 = ["וא\"ר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «satan» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 7 = ["ותוקעין", "ומריעין", "כשהן", "עומדין", "כדי", "לערבב", "השטן"]) ∧
    (purpose = ["כדי","לערבב","השטן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «satan» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 9).take 9 = ["כל", "שנה", "שאין", "תוקעין", "לה", "בתחלתה", "מריעין", "לה", "בסופה"] ∧
     (words.drop 19).take 3 = ["דלא", "איערבב", "שטן"]) ∧
    (reason = ["דלא","איערבב","שטן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRepeatedSoundAndTheAccuser
