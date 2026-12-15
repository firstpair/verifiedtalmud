import VerifiedTalmud.Catalog
/-! 32b:4–5. The flags mark that the entry serves a positive mitzva punishable by karet, the Paschal lamb, and that the barrier to entry is a positive mitzva without karet. A leper whose eighth day falls on Passover eve and who immersed that day may enter only because both hold. Better that a positive mitzva with karet come and override a positive mitzva without karet; a barrier carrying karet would not be overridden. -/
namespace Talmud.LeperEnteringOnPassoverEve
open Catalog

def paragraph4 : List String := ["איתיביה", "רב", "הושעיא", "לעולא", "מצורע", "שחל", "שמיני", "שלו", "להיות", "בערב", "הפסח", "וראה", "קרי", "בו", "ביום", "וטבל"]
def paragraph5 : List String := ["אמרו", "חכמים", "אע\"פ", "שאין", "טבול", "יום", "אחר", "נכנס", "זה", "נכנס", "מוטב", "יבוא", "עשה", "שיש", "בו", "כרת", "וידחה", "עשה", "שאין", "בו", "כרת"]

def words : List String := paragraph4 ++ paragraph5
abbrev entryOverrides (mitzvaWithKaret barrierWithoutKaret : Bool) : Bool := mitzvaWithKaret && barrierWithoutKaret

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 0).take 3 = ["איתיביה", "רב", "הושעיא"]) else
  if p = «ulla» then decide ((words.drop 3).take 1 = ["לעולא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 4).take 7 = ["מצורע", "שחל", "שמיני", "שלו", "להיות", "בערב", "הפסח"]) ∧
    (entryOverrides true true = true ∧ entryOverrides false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 26).take 11 = ["מוטב", "יבוא", "עשה", "שיש", "בו", "כרת", "וידחה", "עשה", "שאין", "בו", "כרת"]) ∧
    (entryOverrides k false = false ∧ entryOverrides true true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.LeperEnteringOnPassoverEve
