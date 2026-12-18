import VerifiedTalmud.Catalog
/-! 67b:22. The mishna at 67a:17 reports Rabbi Akiva in the name of Rabbi Yehoshua. The flag says whether the gatherer performs a real act. One who only deceives the eyes. -/
namespace Talmud.CucumbersBySorcery
open Catalog

def words : List String := ["אמר", "ר'", "עקיבא", "כו':"]

def context67ap17 : List String := ["המכשף", "העושה", "מעשה", "חייב", "ולא", "האוחז", "את", "העינים", "ר\"ע", "אומר", "משום", "ר'", "יהושע", "שנים", "לוקטין", "קשואין", "אחד", "לוקט", "פטור", "ואחד", "לוקט", "חייב", "העושה", "מעשה", "חייב", "האוחז", "את", "העינים", "פטור:"]
abbrev liable2375 (realAct : Bool) : Bool := realAct
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context67ap17.drop 8).take 2 = ["ר\"ע", "אומר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context67ap17.drop 10).take 3 = ["משום", "ר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 3 = ["אמר", "ר'", "עקיבא"]) ∧
    (liable2375 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 1 = ["כו':"]) ∧
    (liable2375 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CucumbersBySorcery
