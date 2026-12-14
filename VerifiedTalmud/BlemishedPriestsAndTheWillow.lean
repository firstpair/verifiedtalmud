import VerifiedTalmud.Catalog
/-! 44a:7–8. He infers that they enter the area between the Hall and the altar to fulfil the willow rite. The inference needs both that the rite was by taking and that blemished priests performed it. Reish Lakish is cited by abbreviation and is not named. He grants neither premise: the willow may have been stood upright rather than taken, and the priests may have been unblemished. His own teaching, through Rabbi Asi, that the willow is a law given to Moses at Sinai, is from Rabbi Neḥunya of the valley of Beit Ḥortan. -/
namespace Talmud.BlemishedPriestsAndTheWillow
open Catalog

def paragraph7 : List String := ["אמר", "ר\"ל", "כהנים", "בעלי", "מומין", "נכנסין", "בין", "האולם", "ולמזבח", "כדי", "לצאת", "בערבה", "א\"ל", "ר'", "יוחנן", "מי", "אמרה", "מי", "אמרה", "הא", "איהו", "אמר", "דא\"ר", "אסי", "א\"ר", "יוחנן", "משום", "ר'", "נחוניא", "איש", "בקעת", "בית", "חורתן", "עשר", "נטיעות", "ערבה", "וניסוך", "המים", "הלכה", "למשה", "מסיני"]
def paragraph8 : List String := ["אלא", "מי", "אמרה", "בנטילה", "דלמא", "בזקיפה", "מי", "אמרה", "בבעלי", "מומין", "דלמא", "בתמימים"]

def words : List String := paragraph7 ++ paragraph8
abbrev inferenceHolds (byTaking byBlemished : Bool) := byTaking && byBlemished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 5 = ["א\"ל", "ר'", "יוחנן", "מי", "אמרה"]) else
  if p = «rabbi-assi» then decide ((words.drop 23).take 1 = ["אסי"]) else
  if p = «nehunya-valley-beit-hortan» then decide ((words.drop 28).take 5 = ["נחוניא", "איש", "בקעת", "בית", "חורתן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «nehunya-valley-beit-hortan» = true ∧
     (words.drop 2).take 7 = ["כהנים", "בעלי", "מומין", "נכנסין", "בין", "האולם", "ולמזבח"]) ∧
    (inferenceHolds true true = true ∧ inferenceHolds t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «nehunya-valley-beit-hortan» = true ∧
     (words.drop 45).take 2 = ["דלמא", "בזקיפה"]) ∧
    (inferenceHolds false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BlemishedPriestsAndTheWillow
