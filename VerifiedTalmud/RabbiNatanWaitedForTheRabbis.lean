import VerifiedTalmud.Catalog
/-! 56a:17–18. The flags mark Rabbi Natan’s view and that the son died. The Rabbis forbid her; Rabbi Natan permits. The flags mark that the relation is forbidden and that the act was done. Rav Amram reports Rav Sheshet on this mishna. -/
namespace Talmud.RabbiNatanWaitedForTheRabbis
open Catalog

def paragraph17 : List String := ["וליפלוג", "רבי", "נתן", "עלייהו", "ברישא", "שביק", "להו", "לרבנן", "עד", "דמסיימי", "מילתייהו", "והדר", "פליג", "עלייהו", "אי", "הכי", "ליתני", "מת", "הבן", "אינה", "אוכלת", "רבי", "נתן", "אומר", "אוכלת", "קשיא:"]
def paragraph18 : List String := ["וכן", "הבא", "על", "אחת", "מכל", "העריות:", "אמר", "רב", "עמרם", "הא", "מלתא", "אמר", "לן", "רב", "ששת"]

def words : List String := paragraph17 ++ paragraph18
abbrev eatsTeruma (natanView sonDied : Bool) : Bool := natanView || !sonDied
abbrev liableForAny (forbiddenRelation act : Bool) : Bool := forbiddenRelation && act

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 0).take 3 = ["וליפלוג", "רבי", "נתן"]) else
  if p = «rav-amram» then decide ((words.drop 32).take 4 = ["אמר", "רב", "עמרם", "הא"]) else
  if p = «rav-sheshet» then decide ((words.drop 37).take 4 = ["אמר", "לן", "רב", "ששת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 17).take 8 = ["מת", "הבן", "אינה", "אוכלת", "רבי", "נתן", "אומר", "אוכלת"]) ∧
    (eatsTeruma false true = false ∧ eatsTeruma true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f a : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 26).take 5 = ["וכן", "הבא", "על", "אחת", "מכל"]) ∧
    (liableForAny true true = true ∧ liableForAny f false = false ∧ liableForAny false a = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

end Talmud.RabbiNatanWaitedForTheRabbis
