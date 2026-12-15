import VerifiedTalmud.Catalog
/-! 12b:8–9. In the suggested reply the owner supplies the full basic amount and charity supplies extra food. Count both in common units. The calculation tests compatibility of the reply without settling whether maintenance is obligatory. -/
namespace Talmud.CharityAsSupplementaryMaintenance
open Catalog

def paragraph8 : List String := ["ת\"ש", "דאמר", "ר'", "יוחנן", "הקוטע", "יד", "עבדו", "של", "חבירו", "נותן", "שבתו", "ורפואתו", "לרבו", "ואותו", "העבד", "ניזון", "מן", "הצדקה", "ש\"מ", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך"]
def paragraph9 : List String := ["הכא", "במאי", "עסקי'", "במעלה", "לו", "מזונות", "אי", "הכי", "אמאי", "ניזון", "מן", "הצדקה", "להעדפה"]

def words : List String := paragraph8 ++ paragraph9
abbrev intake (provided extra : Nat) := provided + extra

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 3 = ["דאמר", "ר'", "יוחנן"] ∧
     (words.drop 13).take 5 = ["ואותו", "העבד", "ניזון", "מן", "הצדקה"] ∧
     (words.drop 30).take 3 = ["במעלה", "לו", "מזונות"] ∧
     (words.drop 39).take 1 = ["להעדפה"]) ∧
    (0 < c → b < intake b c) := by
  refine ⟨by decide, ?_⟩
  unfold intake; omega

theorem consequence (b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 3 = ["ניזון", "מן", "הצדקה"] ∧
     (words.drop 33).take 7 = ["אי", "הכי", "אמאי", "ניזון", "מן", "הצדקה", "להעדפה"]) ∧
    (b < intake b c ↔ 0 < c) := by
  refine ⟨by decide, ?_⟩
  unfold intake; omega

end Talmud.CharityAsSupplementaryMaintenance
