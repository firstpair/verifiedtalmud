import VerifiedTalmud.Catalog
/-! 46a:2–3. Items: 0 blood, 1 other consecrated items. Ulla reads “I have given it to you”: blood is yours, so misuse does not apply to it. The school of Rabbi Yishmael reads “to make atonement”: blood was given for atonement, not for misuse. It is a second source. -/
namespace Talmud.BloodExcludedFromMisuse
open Catalog

def paragraph2 : List String := ["חוץ", "מן", "הדם", "כו':", "מנא", "הני", "מילי", "אמר", "עולא", "אמר", "קרא", "(ויקרא", "יז,", "יא)", "ואני", "נתתיו", "לכם", "שלכם", "יהא"]
def paragraph3 : List String := ["דבי", "רבי", "ישמעאל", "תנא", "אמר", "קרא", "(ויקרא", "יז,", "יא)", "לכפר", "לכפרה", "נתתיו", "ולא", "למעילה"]

def words : List String := paragraph2 ++ paragraph3
abbrev meila (item : Nat) : Bool := item != 0
abbrev derives (p : Person) : Nat := if p = «ulla» then 1 else if p = «rabbi-yishmael-b-elisha» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 8).take 1 = ["עולא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 7 = ["מנא", "הני", "מילי", "אמר", "עולא", "אמר", "קרא"]) ∧
    (meila 0 = false ∧ meila 1 = true ∧ derives «ulla» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 29).take 4 = ["לכפרה", "נתתיו", "ולא", "למעילה"]) ∧
    (derives «rabbi-yishmael-b-elisha» = 2 ∧ meila 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodExcludedFromMisuse
