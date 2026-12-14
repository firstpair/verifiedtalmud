import VerifiedTalmud.Catalog
/-! 58a:10–11. The flag records whether his master made the seal for him. The flag marks a seal of metal, about which the master is particular, as against one of clay. -/
namespace Talmud.SealOfMetalAndOfClay
open Catalog

def paragraph10 : List String := ["לימא", "הא", "דעבד", "ליה", "רביה", "הא", "דעבד", "איהו", "לנפשיה"]
def paragraph11 : List String := ["לא", "אידי", "ואידי", "דעבד", "ליה", "רביה", "וכאן", "בשל", "מתכת", "וכאן", "בשל", "טיט", "וכדרב", "נחמן", "אמר", "רבה", "בר", "אבוה", "דבר", "המקפיד", "עליו", "רבו", "אין", "יוצאין", "בו", "דבר", "שאין", "מקפיד", "עליו", "יוצאין", "בו"]

def words : List String := paragraph10 ++ paragraph11
abbrev firstAnswer (madeByMaster : Bool) := madeByMaster
abbrev particular (metal : Bool) := metal
abbrev mayGoOut (masterParticular : Bool) := !masterParticular

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 22).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 24).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 1).take 8 = ["הא", "דעבד", "ליה", "רביה", "הא", "דעבד", "איהו", "לנפשיה"]) ∧
    (firstAnswer m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 27).take 7 = ["דבר", "המקפיד", "עליו", "רבו", "אין", "יוצאין", "בו"]) ∧
    (mayGoOut (particular m) = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SealOfMetalAndOfClay
