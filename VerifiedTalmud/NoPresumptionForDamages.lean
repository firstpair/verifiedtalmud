import VerifiedTalmud.Catalog
/-! 50b:6–8. The first flag marks a damaging use, the second long use; for damage long use gives no presumption. The first flag marks smoke, Rav Mari’s case; the second a privy, Rav Zevid’s. Rav Mari is left unnamed because the catalog has two entries for him. -/
namespace Talmud.NoPresumptionForDamages
open Catalog

def paragraph6 : List String := ["והאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אין", "חזקה", "לנזקין"]
def paragraph7 : List String := ["אימא", "אין", "דין", "חזקה", "לנזקין"]
def paragraph8 : List String := ["אי", "בעית", "אימא", "לאו", "איתמר", "עלה", "רב", "מרי", "אמר", "בקוטרא", "רב", "זביד", "אמר", "בבית", "הכסא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev presumptionHolds (damage longUse : Bool) := !damage && longUse
abbrev noPresumption (smoke privy : Bool) := smoke || privy

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 4 = ["והאמר", "רב", "נחמן", "אמר"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav-zevid» then decide ((words.drop 25).take 3 = ["רב", "זביד", "אמר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 7).take 3 = ["אין", "חזקה", "לנזקין"]) ∧
    (presumptionHolds true u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 25).take 5 = ["רב", "זביד", "אמר", "בבית", "הכסא"]) ∧
    (noPresumption s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NoPresumptionForDamages
