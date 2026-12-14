import VerifiedTalmud.Catalog
/-! 95a:1–2. Both leniencies concern a beam four handbreadths wide. The width appears in the source as a letter numeral. A true flag selects the version in which they disagree at ten. -/
namespace Talmud.BeamOfFourVersions
open Catalog

def paragraph1 : List String := ["קורה", "ד'", "מתיר", "בחורבה", "ורב", "נחמן", "אמר", "רבה", "בר", "אבוה", "קורה", "ד'", "מתיר", "במים", "מני"]
def paragraph2 : List String := ["להך", "לישנא", "דאמרת", "בעשר", "לא", "פליגי", "בעשר", "ודברי", "הכל", "להך", "לישנא", "דאמרת", "בעשר", "פליגי", "כרב"]

def words : List String := paragraph1 ++ paragraph2
abbrev disputeAtTen (secondVersion : Bool) := secondVersion

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 7).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 29).take 1 = ["כרב"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 2 = ["מתיר", "בחורבה"] ∧
     (words.drop 12).take 2 = ["מתיר", "במים"]) ∧
    (w = 4 → 3 < w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 3 = ["בעשר", "לא", "פליגי"] ∧
     (words.drop 27).take 3 = ["בעשר", "פליגי", "כרב"]) ∧
    (disputeAtTen a ≠ disputeAtTen b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BeamOfFourVersions
