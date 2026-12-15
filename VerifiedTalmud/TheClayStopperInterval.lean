import VerifiedTalmud.Catalog
/-! 69b:4. Rabba bar bar Ḥana reports Yoḥanan’s distinction. Model the three successive durations for clay in a common unit. Removing drying time leaves opening and sealing. The question concerns only the agreed clay case. The plaster case remains disputed. -/
namespace Talmud.TheClayStopperInterval
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מחלוקת", "בשל", "סיד", "אבל", "בשל", "טיט", "דברי", "הכל", "כדי", "שיפתח", "ויגוף", "ויגוב"]

abbrev interval (opening sealing drying : Nat) := opening + sealing + drying

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (o s d : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 12 = ["מחלוקת", "בשל", "סיד", "אבל", "בשל", "טיט", "דברי", "הכל", "כדי", "שיפתח", "ויגוף", "ויגוב"]) ∧
    (interval o s d - d = o + s) := by
  refine ⟨by decide, ?_⟩
  unfold interval; omega

theorem consequence (o s d : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 4 = ["כדי", "שיפתח", "ויגוף", "ויגוב"]) ∧
    (0 < d → o + s < interval o s d) := by
  refine ⟨by decide, ?_⟩
  unfold interval; omega

end Talmud.TheClayStopperInterval
