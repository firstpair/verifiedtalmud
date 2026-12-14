import VerifiedTalmud.Catalog
/-! 56a:2–4. Stage 1 is descent into the pit and stage 2 the skimming. Rava assigns threshold 1 to the Rabbis and threshold 2 to the other view, cited by abbreviation as Rabbi Akiva. Count the skimming of the pit and that of the barrel. -/
namespace Talmud.WineFromThePitOrTheSkimming
open Catalog

def paragraph2 : List String := ["ואינו", "עושה", "יין", "נסך", "עד", "שירד", "לבור:", "והתניא", "יין", "משיקפה"]
def paragraph3 : List String := ["אמר", "רבא", "לא", "קשיא", "הא", "ר\"ע", "הא", "רבנן", "דתנן", "יין", "משירד", "לבור", "ר\"ע", "אומר", "משיקפה"]
def paragraph4 : List String := ["איבעיא", "להו", "קיפוי", "דבור", "או", "קיפוי", "דחבית"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev isWine (stage threshold : Nat) : Bool := decide (threshold ≤ stage)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 19).take 3 = ["יין", "משירד", "לבור"]) ∧
    (isWine 1 1 = true ∧ isWine 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 5 = ["קיפוי", "דבור", "או", "קיפוי", "דחבית"]) ∧
    (p = 1 → b = 1 → p + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WineFromThePitOrTheSkimming
