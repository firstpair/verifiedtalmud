import VerifiedTalmud.Catalog
/-! 134a:11–13. Heirs 1 means the share returns to the brother who testified, 2 that all brothers inherit with him. The flags say the property came from the father and that the man died. To inherit from him and to exempt his wife from levirate marriage. The flags say the man would otherwise have died childless and that he said “this is my son”. -/
namespace Talmud.ThisIsMySonAndTheEstate
open Catalog

def paragraph11 : List String := ["מת", "יחזרו", "נכסים", "למקומן"]
def paragraph12 : List String := ["נפלו", "לו", "נכסים", "ממקום", "אחר", "יירשו", "אחיו", "עמו:"]
def paragraph13 : List String := ["גמ׳", "זה", "בני", "נאמן", "למאי", "הלכתא", "אמר", "רב", "יהודה", "אמר", "שמואל", "ליורשו", "ולפטור", "את", "אשתו", "מן", "היבום"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev heirs (fromFather died : Bool) : Nat := if !died then 0 else if fromFather then 1 else 2
abbrev yibbumRequired (diedChildless saysSon : Bool) : Bool := diedChildless && !saysSon

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 18).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 4 = ["יהודה", "אמר", "שמואל", "ליורשו"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 7 = ["נפלו", "לו", "נכסים", "ממקום", "אחר", "יירשו", "אחיו"]) ∧
    (heirs true true = 1 ∧ heirs false true = 2 ∧ heirs true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 6 = ["ליורשו", "ולפטור", "את", "אשתו", "מן", "היבום"]) ∧
    (yibbumRequired true true = false ∧ yibbumRequired true false = true ∧ yibbumRequired false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThisIsMySonAndTheEstate
