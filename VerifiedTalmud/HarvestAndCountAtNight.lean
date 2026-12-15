import VerifiedTalmud.Catalog
/-! 66a:8–9. The numbers stand for the rites: 0 harvesting, 1 bringing the omer, 2 counting. Harvesting and counting are at night, bringing by day. The two baraitot give ten proofs against the Boethusians; Rava says all are refuted except two, the last tanna of each. -/
namespace Talmud.HarvestAndCountAtNight
open Catalog

def paragraph8 : List String := ["יכול", "יקצור", "ויביא", "ויספור", "בלילה", "תלמוד", "לומר", "מיום", "הביאכם", "הא", "כיצד", "קצירה", "וספירה", "בלילה", "והבאה", "ביום"]
def paragraph9 : List String := ["אמר", "רבא", "כולהו", "אית", "להו", "פירכא", "בר", "מתרתי", "תנאי", "בתראי", "בין", "במתניתא", "קמייתא", "בין", "במתניתא", "בתרייתא", "דלית", "להו", "פירכא"]

def words : List String := paragraph8 ++ paragraph9
abbrev atNight (rite : Nat) : Bool := rite != 1
abbrev unrefuted (total refuted : Nat) : Nat := total - refuted

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 17).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["קצירה", "וספירה", "בלילה", "והבאה", "ביום"]) ∧
    (atNight 0 = true ∧ atNight 2 = true ∧ atNight 1 = false ∧ ((List.range 3).filter atNight).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["כולהו", "אית", "להו", "פירכא", "בר", "מתרתי"]) ∧
    (unrefuted 10 8 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HarvestAndCountAtNight
