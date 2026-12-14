import VerifiedTalmud.Catalog
/-! 10b:3–5. Only one of the two; the first number counts Samaritan witnesses, the second Israelite ones. The witnesses of a bill of divorce sign only in each other’s presence, Rav Ashi explains, as a decree for “all of you”; two Samaritans would not be valid. -/
namespace Talmud.OneSamaritanWitnessSigningTogether
open Catalog

def paragraph3 : List String := ["א\"ר", "פפא", "זאת", "אומרת", "עדי", "הגט", "אין", "חותמין", "זה", "בלא", "זה"]
def paragraph4 : List String := ["מאי", "טעמא", "אמר", "רב", "אשי", "גזירה", "משום", "כולכם"]
def paragraph5 : List String := ["גופא", "אמר", "רבי", "אלעזר", "לא", "הכשירו", "בו", "אלא", "עד", "אחד", "כותי", "בלבד", "מאי", "קמ\"ל", "תנינא", "כל", "גט", "שיש", "עליו", "עד", "כותי", "פסול", "כו'"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev validWithSamaritans (samaritanWitnesses : Nat) (israelites : Nat) := samaritanWitnesses ≤ 1 ∧ samaritanWitnesses + israelites = 2

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 3 = ["פפא", "זאת", "אומרת"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 4 = ["אמר", "רב", "אשי", "גזירה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 20).take 4 = ["אמר", "רבי", "אלעזר", "לא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 23).take 8 = ["לא", "הכשירו", "בו", "אלא", "עד", "אחד", "כותי", "בלבד"]) ∧
    (k = 1 → validWithSamaritans k 1) := by
  refine ⟨by decide, ?_⟩
  unfold validWithSamaritans
  omega

theorem consequence (k : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 7 = ["עדי", "הגט", "אין", "חותמין", "זה", "בלא", "זה"]) ∧
    (k = 2 → ¬ validWithSamaritans k 0) := by
  refine ⟨by decide, ?_⟩
  unfold validWithSamaritans
  omega

end Talmud.OneSamaritanWitnessSigningTogether
