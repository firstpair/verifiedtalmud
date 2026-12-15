import VerifiedTalmud.Catalog
/-! 30b:9–10. The first flag marks Rabbi Akiva’s view, the second a boundary derived from a verse. He derived the two-thousand-cubit limit from the verses on the Levite cities, so for him it is Torah law. One Sage holds they are Torah law, the other that they are rabbinic; on the other view the verse does not make them Torah law. -/
namespace Talmud.ShabbatBoundariesFromTheTorahOrTheSages
open Catalog

def paragraph9 : List String := ["בו", "ביום", "דרש", "רבי", "עקיבא", "וכו'"]
def paragraph10 : List String := ["במאי", "קא", "מיפלגי", "מר", "סבר", "תחומין", "דאורייתא", "ומר", "סבר", "דרבנן"]

def words : List String := paragraph9 ++ paragraph10
abbrev boundaryFromTorah (akivaView derivedFromVerse : Bool) : Bool := akivaView && derivedFromVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["בו", "ביום", "דרש", "רבי", "עקיבא"]) ∧
    (boundaryFromTorah true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 7 = ["מר", "סבר", "תחומין", "דאורייתא", "ומר", "סבר", "דרבנן"]) ∧
    (boundaryFromTorah false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShabbatBoundariesFromTheTorahOrTheSages
