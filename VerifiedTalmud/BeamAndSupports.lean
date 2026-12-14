import VerifiedTalmud.Catalog
/-! 14a:3–4. A true flag denotes the beam and a false flag its supports. Measure the gap in handbreadths. Rav Sheshet’s case begins at three. -/
namespace Talmud.BeamAndSupports
open Catalog

def paragraph3 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "קורה", "שאמרו", "צריכה", "שתהא", "בריאה", "כדי", "לקבל", "אריח", "ומעמידי", "קורה", "אינן", "צריכין", "שיהיו", "בריאין", "כדי", "לקבל", "קורה", "ואריח", "ורב", "חסדא", "אמר", "אחד", "זה", "ואחד", "זה", "צריכין", "שיהיו", "בריאין", "כדי", "לקבל", "קורה", "ואריח"]
def paragraph4 : List String := ["אמר", "רב", "ששת", "הניח", "קורה", "על", "גבי", "מבוי", "ופרס", "עליה", "מחצלת", "והגביה", "מן", "הקרקע", "שלשה", "קורה", "אין", "כאן", "מחיצה", "אין", "כאן", "קורה", "אין", "כאן", "דהא", "מיכסיא", "מחיצה", "אין", "כאן", "דהויא", "לה", "מחיצה", "שהגדיים", "בוקעין", "בה"]

def words : List String := paragraph3 ++ paragraph4
abbrev rabbahNeeds (isBeam : Bool) := isBeam
abbrev hisdaNeeds (_isBeam : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 1).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 24).take 1 = ["חסדא"]) else
  if p = «rav-sheshet» then decide ((words.drop 39).take 1 = ["ששת"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 13).take 6 = ["ומעמידי", "קורה", "אינן", "צריכין", "שיהיו", "בריאין"] ∧
     (words.drop 26).take 7 = ["אחד", "זה", "ואחד", "זה", "צריכין", "שיהיו", "בריאין"]) ∧
    (rabbahNeeds b ≠ hisdaNeeds b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (g : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 48).take 4 = ["והגביה", "מן", "הקרקע", "שלשה"]) ∧
    (3 ≤ g ↔ ¬ g < 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BeamAndSupports
