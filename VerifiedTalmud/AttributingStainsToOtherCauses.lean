import VerifiedTalmud.Catalog
/-! 58b:9–11. Knowledge is coded 2 for certain, 1 for uncertain and 0 for absent: first whether she was exposed to the other cause, then whether it could have marked her. Rabbi attributed a stain to sycamore sap that was certainly present. Rabbi Meir, who attributed one to eye salve, is written as an abbreviation and is not linked. If she certainly passed and blood may have sprayed on her, she attributes the stain; if it is uncertain whether she passed at all, she is impure. -/
namespace Talmud.AttributingStainsToOtherCauses
open Catalog

def paragraph9 : List String := ["גמ׳", "תנינא", "להא", "דת\"ר", "מעשה", "ותלה", "ר\"מ", "בקילור", "ורבי", "תלה", "בשרף", "שקמה"]
def paragraph10 : List String := ["או", "שישבה", "ישבה", "אין", "לא", "ישבה", "לא"]
def paragraph11 : List String := ["תנינא", "להא", "דת\"ר", "עברה", "בשוק", "של", "טבחים", "ספק", "ניתז", "עליה", "ספק", "לא", "ניתז", "עליה", "תולה", "ספק", "עברה", "ספק", "לא", "עברה", "טמאה:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev attributes (passed sprayed : Nat) : Bool := passed == 2 && decide (1 ≤ sprayed)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 3 = ["ורבי", "תלה", "בשרף"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 4 = ["ורבי", "תלה", "בשרף", "שקמה"]) ∧
    (attributes 2 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 26).take 14 = ["ספק", "ניתז", "עליה", "ספק", "לא", "ניתז", "עליה", "תולה", "ספק", "עברה", "ספק", "לא", "עברה", "טמאה:"]) ∧
    (attributes 2 1 = true ∧ attributes 1 1 = false ∧ attributes 2 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AttributingStainsToOtherCauses
