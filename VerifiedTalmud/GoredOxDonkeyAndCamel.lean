import VerifiedTalmud.Catalog
/-! 37a:24–25. The count is of the kinds it gored. Even on Rav Pappa’s view, that forewarning for one kind does not carry over, an ox that gored three kinds is forewarned for all. It gored, did not gore, gored, and so on three times, and becomes forewarned intermittently for oxen. -/
namespace Talmud.GoredOxDonkeyAndCamel
open Catalog

def paragraph24 : List String := ["ואת\"ל", "נמי", "איתא", "לדרב", "פפא", "נגח", "שור", "חמור", "וגמל", "נעשה", "מועד", "לכל:"]
def paragraph25 : List String := ["ת\"ר", "ראה", "שור", "נגח", "שור", "לא", "נגח", "שור", "נגח", "שור", "לא", "נגח", "שור", "נגח", "שור", "לא", "נגח", "נעשה", "מועד", "לסירוגין", "לשוורים:"]

def words : List String := paragraph24 ++ paragraph25
abbrev forewarnedForAll (distinctKinds : Nat) : Bool := decide (distinctKinds ≥ 3)
abbrev intermittent (gores : List Bool) : Bool := decide (gores = [true, false, true, false, true, false])

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["לדרב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 6 = ["נגח", "שור", "חמור", "וגמל", "נעשה", "מועד"]) ∧
    (forewarnedForAll 3 = true ∧ forewarnedForAll 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 29).take 3 = ["נעשה", "מועד", "לסירוגין"]) ∧
    (intermittent [true, false, true, false, true, false] = true ∧ intermittent [true, true, true] = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoredOxDonkeyAndCamel
