import VerifiedTalmud.Catalog
/-! 107b:14. View 0 is Ulla’s explanation, which needs the words “matures and marries”; view 1 is Shmuel’s, which would need “matures and declares”. The mishna’s wording is 0, so it fits Ulla. Ulla and Shmuel are the Amoraim. Shmuel’s explanation needs wording 1, “until she matures and declares”, but the mishna says wording 0. The difference is the difficulty. -/
namespace Talmud.UntilSheMaturesOrMarries
open Catalog

def words : List String := ["בשלמא", "עולא", "היינו", "דקתני", "עד", "שתגדיל", "ותנשא", "אלא", "לשמואל", "עד", "שתגדיל", "ותאמר", "מיבעי", "ליה", "קשיא:"]

abbrev fitsWording (view wording : Nat) : Bool := decide (view = wording)
abbrev wordingNeeded (view : Nat) : Nat := view

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["לשמואל"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["בשלמא", "עולא", "היינו", "דקתני", "עד", "שתגדיל", "ותנשא"]) ∧
    (fitsWording 0 0 = true ∧ fitsWording (wordingNeeded 1) 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 5 = ["עד", "שתגדיל", "ותאמר", "מיבעי", "ליה"]) ∧
    (wordingNeeded 1 ≠ 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilSheMaturesOrMarries
