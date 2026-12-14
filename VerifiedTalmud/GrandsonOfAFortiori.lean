import VerifiedTalmud.Catalog
/-! 50b:10–11. Count the a fortiori steps: one to show that what is derived by verbal analogy may teach by a fortiori, a second to derive the matter, and the teaching step makes three generations below the original. Here the derived matter is two steps from the first inference, a grandson. The flags mark that a matter derived by juxtaposition teaches by a fortiori, and that a matter derived by a fortiori is the stronger case. The school of Rabbi Yishmael supplies both premises; Ravina, cited beside Rava for the first, is not linked because the name has several bearers. -/
namespace Talmud.GrandsonOfAFortiori
open Catalog

def paragraph10 : List String := ["וזהו", "ק\"ו", "בן", "ק\"ו", "בן", "בנו", "של", "ק\"ו", "הוא"]
def paragraph11 : List String := ["אלא", "ק\"ו", "ומה", "היקש", "שאינו", "למד", "בהיקש", "אי", "מדרבא", "אי", "מדרבינא", "מלמד", "בק\"ו", "מדתנא", "דבי", "רבי", "ישמעאל", "ק\"ו", "הלמד", "מהיקש", "מדתני", "דבי", "רבי", "ישמעאל", "אינו", "דין", "שילמד", "בק\"ו", "וזהו", "ק\"ו", "בן", "קל", "וחומר."]

def words : List String := paragraph10 ++ paragraph11
abbrev generation (derivedSteps teachingStep : Nat) : Nat := derivedSteps + teachingStep
abbrev strongerTeaches (weakerTeaches strongerCase : Bool) : Bool := weakerTeaches && strongerCase

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 16).take 2 = ["אי", "מדרבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 22).take 4 = ["מדתנא", "דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (d t : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 3 = ["בן", "בנו", "של"]) ∧
    (d = 1 → t = 1 → generation d t = 2) := by
  refine ⟨by decide, ?_⟩
  unfold generation
  omega

theorem consequence (w s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 5 = ["ומה", "היקש", "שאינו", "למד", "בהיקש"] ∧
     (words.drop 33).take 4 = ["אינו", "דין", "שילמד", "בק\"ו"]) ∧
    (strongerTeaches w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.GrandsonOfAFortiori
