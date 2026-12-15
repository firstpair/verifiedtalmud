import VerifiedTalmud.Catalog
/-! 4a:8–9. The first flag marks that he said one is not flogged, the second that he said elsewhere that one is flogged. If both are his, his statements contradict. View 1 is the answer that his simple statement speaks of another case; view 0 is the contradiction. The Gemara answers with view 1. He is the Amora Rabbi Yose son of Rabbi Ḥanina. -/
namespace Talmud.RabbiYoseSonOfRabbiChaninaOnLashes
open Catalog

def paragraph8 : List String := ["אלא", "ר'", "יוסי", "בר'", "חנינא", "דאמר", "אינו", "לוקה", "לימא", "קשיא", "דר'", "יוסי", "בר'", "חנינא", "אדר'", "יוסי", "ברבי", "חנינא"]
def paragraph9 : List String := ["לא", "רבי", "יוסי", "ברבי", "חנינא"]

def words : List String := paragraph8 ++ paragraph9
abbrev contradicts (saysNotFlogged saysFlogged : Bool) : Bool := saysNotFlogged && saysFlogged
abbrev resolvedSpeaker (view : Nat) : Bool := view = 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 4 = ["ר'", "יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 8).take 10 = ["לימא", "קשיא", "דר'", "יוסי", "בר'", "חנינא", "אדר'", "יוסי", "ברבי", "חנינא"]) ∧
    (contradicts true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 18).take 5 = ["לא", "רבי", "יוסי", "ברבי", "חנינא"]) ∧
    (resolvedSpeaker 1 = true ∧ resolvedSpeaker 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYoseSonOfRabbiChaninaOnLashes
