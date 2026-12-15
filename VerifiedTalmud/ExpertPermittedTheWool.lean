import VerifiedTalmud.Catalog
/-! 26a:4–5. The first flag marks that an expert permitted the animal before the wool fell, the second Rabbi Yosei’s view. The first tanna permits it only if an expert permitted the animal. The flags are as above. Rabbi Yosei permits it even when no expert permitted the animal; he is the Tanna Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.ExpertPermittedTheWool
open Catalog

def paragraph4 : List String := ["ר'", "יוסי", "היינו", "תנא", "קמא", "אלא", "לאו", "התירו", "מומחה", "איכא", "בינייהו"]
def paragraph5 : List String := ["דתנא", "קמא", "סבר", "התירו", "מומחה", "אין", "ואי", "לא", "לא", "ואתא", "ר'", "יוסי", "למימר", "אע\"ג", "דלא", "התירו", "מומחה"]

def words : List String := paragraph4 ++ paragraph5
abbrev woolPermitted (expertPermitted followsYosei : Bool) : Bool := expertPermitted || followsYosei

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["ר'", "יוסי", "היינו"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 9 = ["דתנא", "קמא", "סבר", "התירו", "מומחה", "אין", "ואי", "לא", "לא"]) ∧
    (woolPermitted e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 4 = ["ואתא", "ר'", "יוסי", "למימר"]) ∧
    (woolPermitted e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExpertPermittedTheWool
