import VerifiedTalmud.Catalog
/-! 37b:1–2. The flags mark that he sold the land and kept the trees. The trees harm the land, so he must have kept their ground; otherwise the buyer could tell him to uproot them and go. The flags mark that we follow Rabbi Akiva and that the trees were sold. Rabbi Akiva says a seller sells generously, so the buyer has the ground; the Rabbis say he does not. ר"ע is Rabbi Akiva. -/
namespace Talmud.TreesSoldLandRetained
open Catalog

def paragraph1 : List String := ["דקמכחשי", "בארעא", "שיורי", "שייר", "דאי", "לא", "שייר", "לימא", "ליה", "עקור", "אילנא", "וזיל"]
def paragraph2 : List String := ["מכר", "אילנות", "ושייר", "קרקע", "לפניו", "פלוגתא", "דר\"ע", "ורבנן", "לר\"ע", "דאמר", "מוכר", "בעין", "יפה", "מוכר", "אית", "ליה", "לרבנן", "לית", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev sellerKeepsGround (soldLand keptTrees : Bool) : Bool := soldLand && keptTrees
abbrev buyerGetsGround (akivaView soldTrees : Bool) : Bool := akivaView && soldTrees

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 20).take 1 = ["לר\"ע"]) else
  false

theorem textualCase (l t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 5 = ["לימא", "ליה", "עקור", "אילנא", "וזיל"]) ∧
    (sellerKeepsGround l t = true ↔ l = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

theorem consequence (a t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 4 = ["מוכר", "בעין", "יפה", "מוכר"]) ∧
    (buyerGetsGround a t = true ↔ a = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.TreesSoldLandRetained
