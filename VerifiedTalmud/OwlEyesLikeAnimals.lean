import VerifiedTalmud.Catalog
/-! 23a:15–16. Rabbi Meir’s view is accepted for animals and beasts, the Sages’ for birds; the first flag marks an animal, the second eyes set forward as a human’s. Animals are like humans because their eyes face forward, and owls also have forward eyes, so owls would follow Rabbi Meir as well. -/
namespace Talmud.OwlEyesLikeAnimals
open Catalog

def paragraph15 : List String := ["מיתיבי", "ר'", "חנינא", "בן", "(אנטיגנוס)", "אומר", "נראין", "דברי", "ר\"מ", "בבהמה", "וחיה", "ודברי", "חכמים", "בעופות"]
def paragraph16 : List String := ["מאי", "עופות", "אילימא", "בקריא", "וקיפופא", "מ\"ש", "בהמה", "וחיה", "דעיניהן", "הולכות", "לפניהן", "כשל", "אדם", "קריא", "וקיפופא", "נמי"]

def words : List String := paragraph15 ++ paragraph16
abbrev follows (animal eyesForward : Bool) : String := if animal || eyesForward then "Meir" else "Sages"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 2).take 3 = ["חנינא", "בן", "(אנטיגנוס)"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["דברי", "ר\"מ"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 8 = ["נראין", "דברי", "ר\"מ", "בבהמה", "וחיה", "ודברי", "חכמים", "בעופות"]) ∧
    (follows true e = "Meir" ∧ follows false false = "Sages") := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 8 = ["דעיניהן", "הולכות", "לפניהן", "כשל", "אדם", "קריא", "וקיפופא", "נמי"]) ∧
    (follows false true = "Meir") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OwlEyesLikeAnimals
