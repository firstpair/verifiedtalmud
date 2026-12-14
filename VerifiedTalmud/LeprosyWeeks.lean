import VerifiedTalmud.Catalog
/-! 8b:9–11. Count whole weeks of seven days, as the Mishnah states the limits. The Gemara assigns the lower limit to marks on people and the upper to houses. Rav Pappa attaches the two to the two halves of a verse. -/
namespace Talmud.LeprosyWeeks
open Catalog

def paragraph9 : List String := ["מתני׳", "אין", "בנגעים", "פחות", "משבוע", "אחד", "ולא", "יתר", "על", "שלשה", "שבועות:"]
def paragraph10 : List String := ["גמ׳", "פחות", "משבוע", "נגעי", "אדם", "ולא", "יתר", "על", "שלשה", "שבועות", "נגעי", "בתים"]
def paragraph11 : List String := ["אמר", "רב", "פפא", "(תהלים", "לו,", "ז)", "צדקתך", "כהררי", "אל", "אלו", "נגעי", "אדם", "משפטיך", "תהום", "רבה", "אלו", "נגעי", "בתים"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
def within (w : Nat) := 1 ≤ w ∧ w ≤ 3

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 25).take 1 = ["פפא"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 9 = ["אין", "בנגעים", "פחות", "משבוע", "אחד", "ולא", "יתר", "על", "שלשה"]) ∧
    (within w → 7 ≤ 7*w ∧ 7*w ≤ 21) := by
  refine ⟨by decide, ?_⟩
  unfold within
  omega

theorem consequence (w : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 11 = ["פחות", "משבוע", "נגעי", "אדם", "ולא", "יתר", "על", "שלשה", "שבועות", "נגעי", "בתים"] ∧
     (words.drop 32).take 3 = ["אלו", "נגעי", "אדם"]) ∧
    (w = 3 → 7*w = 21) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LeprosyWeeks
