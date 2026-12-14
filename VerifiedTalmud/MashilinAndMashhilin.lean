import VerifiedTalmud.Catalog
/-! 35b:8–9. Readings: 0 mashilin, 1 mashḥilin. Each Sage teaches a different one. Rav Natan, the Babylonian amora, has no catalog entry. Mar Zutra finds support for both readings, from “your olive shall drop” and from the mishna on a limping animal; other readings are discussed later and are not modeled here. -/
namespace Talmud.MashilinAndMashhilin
open Catalog

def paragraph8 : List String := ["גמ׳", "אתמר", "רב", "יהודה", "ורב", "נתן", "חד", "תני", "משילין", "וחד", "תני", "משחילין"]
def paragraph9 : List String := ["אמר", "מר", "זוטרא", "מאן", "דתני", "משילין", "לא", "משתבש", "ומאן", "דתני", "משחילין", "לא", "משתבש", "מאן", "דתני", "משילין", "לא", "משתבש", "דכתיב", "(דברים", "כח,", "מ)", "כי", "ישל", "זיתך", "ומאן", "דתני", "משחילין", "לא", "משתבש", "דתנן", "השחול", "והכסול", "שחול", "שנשמטה", "ירכו", "כסול", "שאחד", "מירכותיו", "גבוהה", "מחברתה"]

def words : List String := paragraph8 ++ paragraph9
abbrev versions (first second : Nat) : Nat := if first == second then 1 else 2
abbrev supported (version : Nat) (zutra : Bool) : Bool := zutra && decide (version ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 4 = ["רב", "יהודה", "ורב", "נתן"]) else
  if p = «mar-zutra» then decide ((words.drop 13).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 6).take 6 = ["חד", "תני", "משילין", "וחד", "תני", "משחילין"]) ∧
    (versions 0 1 = 2 ∧ versions 0 0 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 15).take 10 = ["מאן", "דתני", "משילין", "לא", "משתבש", "ומאן", "דתני", "משחילין", "לא", "משתבש"]) ∧
    (supported 0 true = true ∧ supported 1 true = true ∧ supported 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MashilinAndMashhilin
