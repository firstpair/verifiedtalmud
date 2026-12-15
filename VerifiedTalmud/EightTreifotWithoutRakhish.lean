import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43a:2. Ulla lists them in four pairs: perforated and severed, removed and missing, torn and clawed, fallen and broken. Four pairs make eight. The flags mark that the defect falls under one of the eight kinds and that it is only a disease of the organ. Ulla’s list excludes the disease Rakhish bar Pappa mentioned, so only a defect inside the eight that is not mere disease renders the animal a tereifa. -/
namespace Talmud.EightTreifotWithoutRakhish
open Catalog

def words : List String := ["אמר", "עולא", "ח'", "מיני", "טרפות", "נאמרו", "לו", "למשה", "בסיני", "נקובה", "ופסוקה", "נטולה", "וחסורה", "קרועה", "ודרוסה", "נפולה", "ושבורה", "לאפוקי", "לקותא", "דרכיש", "בר", "פפא"]

abbrev treifotKinds (pairs : Nat) : Nat := 2 * pairs
abbrev treifaForUlla (inTheEight diseaseOnly : Bool) : Bool := inTheEight && !diseaseOnly

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «moses» then decide ((words.drop 7).take 1 = ["למשה"]) else
  if p = «rakhish-b-pappa» then decide ((words.drop 19).take 3 = ["דרכיש", "בר", "פפא"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «moses» = true ∧
     inPassage «rakhish-b-pappa» = true ∧
     (words.drop 2).take 7 = ["ח'", "מיני", "טרפות", "נאמרו", "לו", "למשה", "בסיני"]) ∧
    (p = 4 → treifotKinds p = 8) := by
  refine ⟨by decide, ?_⟩
  unfold treifotKinds
  omega

theorem consequence (e d : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «moses» = true ∧
     inPassage «rakhish-b-pappa» = true ∧
     (words.drop 17).take 5 = ["לאפוקי", "לקותא", "דרכיש", "בר", "פפא"]) ∧
    (treifaForUlla e d = true ↔ e = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.EightTreifotWithoutRakhish
