import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:7–8. Shmuel’s ruling names the thin wafer; the Gemara says a thick one certainly does not reduce it. A thick wafer is still fit for him; a thin one becomes repulsive. -/
namespace Talmud.ThinWaferInWindow
open Catalog

def paragraph7 : List String := ["אמר", "ר'", "טובי", "בר", "קיסנא", "אמר", "שמואל", "רקיק", "אינו", "ממעט", "בחלון", "מאי", "איריא", "רקיק", "אפילו", "עבה", "נמי"]
def paragraph8 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "עבה", "כיון", "דאיחזי", "ליה", "לא", "מבטיל", "ליה", "אבל", "רקיק", "דממאיס", "אימא", "בטולי", "מבטיל", "ליה", "קמ\"ל"]

def words : List String := paragraph7 ++ paragraph8
abbrev reduces (thick : Bool) : Bool := false
abbrev mightBeNullified (thick : Bool) := !thick

def inPassage (p : Person) : Bool :=
  if p = «rav-tovi-b-kisna» then decide ((words.drop 2).take 3 = ["טובי", "בר", "קיסנא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-tovi-b-kisna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 4 = ["רקיק", "אינו", "ממעט", "בחלון"]) ∧
    (reduces false = false ∧ reduces true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-tovi-b-kisna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 29).take 7 = ["אבל", "רקיק", "דממאיס", "אימא", "בטולי", "מבטיל", "ליה"]) ∧
    (mightBeNullified t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThinWaferInWindow
