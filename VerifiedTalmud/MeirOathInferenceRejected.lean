import VerifiedTalmud.Catalog
/-! 100b:15–16. The flag says whether the reply is read as a contrast. Read so, Rabbi Meir requires an oath on slaves and land. Read as “just as”, the Rabbis only ask Rabbi Meir to extend his concession about land to slaves, so nothing follows about his view. -/
namespace Talmud.MeirOathInferenceRejected
open Catalog

def paragraph15 : List String := ["לאו", "מכלל", "דר\"מ", "סבר", "נשבעין"]
def paragraph16 : List String := ["ממאי", "דלמא", "כשם", "קאמרו", "ליה", "כי", "היכי", "דאודית", "לן", "בקרקעות", "אודי", "לן", "נמי", "בעבדים"]

def words : List String := paragraph15 ++ paragraph16
abbrev inferred2345 (contrastive : Bool) : Bool := contrastive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 4 = ["מכלל", "דר\"מ", "סבר", "נשבעין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["לאו", "מכלל", "דר\"מ", "סבר", "נשבעין"]) ∧
    (inferred2345 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 13 = ["דלמא", "כשם", "קאמרו", "ליה", "כי", "היכי", "דאודית", "לן", "בקרקעות", "אודי", "לן", "נמי", "בעבדים"]) ∧
    (inferred2345 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeirOathInferenceRejected
