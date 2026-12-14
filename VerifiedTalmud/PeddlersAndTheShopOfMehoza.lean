import VerifiedTalmud.Catalog
/-! 29b:1–2. The flags mark that the owner is a travelling peddler and that he made the claim himself. Mar Zutra concedes that for peddlers the court makes the claim. The flags mark use by day, use by night, and a shop used only by day. Rav Huna concedes that day use suffices for such a shop. -/
namespace Talmud.PeddlersAndTheShopOfMehoza
open Catalog

def paragraph1 : List String := ["ומודי", "מר", "זוטרא", "ברוכלין", "המחזירין", "בעיירות", "דאע\"ג", "דלא", "טען", "טענינן", "ליה", "אנן"]
def paragraph2 : List String := ["ומודה", "רב", "הונא", "בחנותא", "דמחוזא", "דליממא", "עבידא", "לליליא", "לא", "עבידא"]

def words : List String := paragraph1 ++ paragraph2
abbrev courtClaims (peddler claimed : Bool) : Bool := peddler || claimed
abbrev presumption (dayUse nightUse dayShop : Bool) : Bool := dayUse && (nightUse || dayShop)

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 4 = ["ומודי", "מר", "זוטרא", "ברוכלין"]) else
  if p = «rav-huna» then decide ((words.drop 12).take 4 = ["ומודה", "רב", "הונא", "בחנותא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 5 = ["דלא", "טען", "טענינן", "ליה", "אנן"]) ∧
    (courtClaims true c = true ∧ courtClaims false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n s : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 17).take 5 = ["דליממא", "עבידא", "לליליא", "לא", "עבידא"]) ∧
    (presumption true false true = true ∧ presumption true false false = false ∧ presumption false n s = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

end Talmud.PeddlersAndTheShopOfMehoza
