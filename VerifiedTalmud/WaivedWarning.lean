import VerifiedTalmud.Catalog
/-! 88a:19. Rabbi Yoshiya reports three matters from Zeira of the men of Jerusalem, who is not identified with a catalog entry. This paragraph quotes the first. The flags record a warning given and a later waiver. -/
namespace Talmud.WaivedWarning
open Catalog

def words : List String := ["ת\"ש", "דאמר", "רבי", "יאשיה", "שלשה", "דברים", "סח", "לי", "זעירא", "מאנשי", "ירושלים", "בעל", "שמחל", "על", "קינויו", "קינויו", "מחול"]

abbrev inForce (warned waived : Bool) := warned && !waived

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 3).take 1 = ["יאשיה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 4).take 7 = ["שלשה", "דברים", "סח", "לי", "זעירא", "מאנשי", "ירושלים"]) ∧
    (n = 3 → n - 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w v : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 11).take 6 = ["בעל", "שמחל", "על", "קינויו", "קינויו", "מחול"]) ∧
    (inForce w v = true ↔ w = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases v <;> decide

end Talmud.WaivedWarning
