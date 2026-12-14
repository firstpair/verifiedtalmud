import VerifiedTalmud.Catalog
/-! 3a:15–16. View 1 is their proposal: a gentile’s share of an ear exempts when it is in the offspring, but in the mother only a larger share does. View 2 is Rav Pappa’s: both verses say “all,” so there is no difference. -/
namespace Talmud.GentileShareInFetusOrMother
open Catalog

def paragraph15 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "פפא", "הא", "דרב", "הונא", "ורב", "חסדא", "ורבא", "לא", "פליגי", "הא", "בו", "הא", "באמו"]
def paragraph16 : List String := ["אמר", "להו", "רב", "פפא", "מאי", "שנא", "בו", "דבעינן", "כל", "בכור", "וליכא", "אמו", "נמי", "בעינן", "(שמות", "לד,", "יט)", "כל", "מקנך", "תזכר", "וליכא", "אלא", "לא", "שנא"]

def words : List String := paragraph15 ++ paragraph16
abbrev exemptBy (view : Nat) (inMother earOnly : Bool) := if view = 1 then !(inMother && earOnly) else true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["דרב", "פפא"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["דרב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 8).take 2 = ["ורב", "חסדא"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["ורבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["לא", "פליגי", "הא", "בו", "הא", "באמו"]) ∧
    (exemptBy 1 false e = true ∧ (exemptBy 1 true e = true ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m e : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 3 = ["אלא", "לא", "שנא"]) ∧
    (exemptBy 2 m e = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.GentileShareInFetusOrMother
