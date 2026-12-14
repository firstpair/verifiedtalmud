import VerifiedTalmud.Catalog
/-! 6a:2–3. The first flag marks that the owner can buy off the tax collector with money and the second an animal set aside for the arnona tax. He exempts it; only an animal not owed for the tax remains subject. -/
namespace Talmud.TaxAnimalAndFirstborn
open Catalog

def paragraph2 : List String := ["בעו", "מיניה", "מרבא", "בהמת", "ארנונא", "חייבת", "בבכורה", "או", "אין", "חייבת", "בבכורה", "כל", "היכא", "דמצי", "מסלק", "ליה", "בזוזי", "לא", "קא", "מיבעיא", "לן", "דחייב"]
def paragraph3 : List String := ["כי", "קא", "מיבעיא", "לן", "היכא", "דלא", "מצי", "מסלק", "ליה", "בזוזי", "מאי", "אמר", "להו", "פטורה", "והתניא", "חייבת", "התם", "דמצי", "מסלק", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev firstbornDue (canBuyOut taxAnimal : Bool) := !taxAnimal || canBuyOut

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["מרבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 11 = ["כל", "היכא", "דמצי", "מסלק", "ליה", "בזוזי", "לא", "קא", "מיבעיא", "לן", "דחייב"]) ∧
    (firstbornDue true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 26).take 10 = ["היכא", "דלא", "מצי", "מסלק", "ליה", "בזוזי", "מאי", "אמר", "להו", "פטורה"]) ∧
    (firstbornDue false t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TaxAnimalAndFirstborn
