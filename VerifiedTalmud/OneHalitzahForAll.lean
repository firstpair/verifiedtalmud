import VerifiedTalmud.Catalog
/-! 26b:8–9. A true flag selects Rav’s own view. The answer given is that the earlier line spoke for those who affirm a bond. The preceding lines describe three widows falling one after another. Without Shmuel’s rule the model counts one act for each. -/
namespace Talmud.OneHalitzahForAll
open Catalog

def paragraph8 : List String := ["והאמר", "רב", "אין", "זיקה", "לדברי", "האומר", "יש", "זיקה", "קאמר"]
def paragraph9 : List String := ["ושמואל", "אמר", "אחד", "חולץ", "לכולן", "מכדי", "שמעינן", "ליה", "לשמואל", "דאמר", "חליצה", "מעליא", "בעינן", "דאמר", "שמואל"]

def words : List String := paragraph8 ++ paragraph9
abbrev bond (ravView : Bool) := !ravView
abbrev needed (shmuel : Bool) (widows : Nat) : Nat := if shmuel then 1 else widows

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["והאמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 2 = ["אין", "זיקה"]) ∧
    (bond r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 3 = ["אחד", "חולץ", "לכולן"]) ∧
    (needed true 3 = 1 ∧ needed false 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneHalitzahForAll
