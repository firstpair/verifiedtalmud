import VerifiedTalmud.Catalog
/-! 23a:18. In the reconstructed statement, Rabbi Ḥanina ben Antigonus adds two birds to the animal side. Relative to a rule for nonbirds alone, these are exactly the additions. Restricting to birds, the complementary group is precisely the birds outside both exceptions. There Rabbi Meir agrees with the Sages. -/
namespace Talmud.HaninaAndTheTwoExceptionalBirds
open Catalog

def words : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "ר'", "חנינא", "בן", "אנטיגנוס", "אומר", "נראין", "דברי", "ר\"מ", "בבהמה", "וחיה", "והוא", "הדין", "לקריא", "וקיפופא", "ודברי", "חכמים", "בשאר", "עופות", "שאף", "ר\"מ", "לא", "נחלק", "עמהם", "אלא", "בקריא", "וקיפופא", "אבל", "בשאר", "עופות", "מודי", "להו"]

def followsMeir (bird one two : Bool) := !bird || one || two

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 5).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (b x y : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 9).take 5 = ["נראין", "דברי", "ר\"מ", "בבהמה", "וחיה"] ∧
     (words.drop 14).take 4 = ["והוא", "הדין", "לקריא", "וקיפופא"]) ∧
    (followsMeir b x y ≠ (!b) ↔ b = true ∧ (x = true ∨ y = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases x <;> cases y <;> decide

theorem consequence (x y : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 27).take 8 = ["אלא", "בקריא", "וקיפופא", "אבל", "בשאר", "עופות", "מודי", "להו"]) ∧
    (followsMeir true x y = false ↔ x = false ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.HaninaAndTheTwoExceptionalBirds
