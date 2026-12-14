import VerifiedTalmud.Catalog
/-! 38b:8–9. An innocuous ox pays half damage and a forewarned ox full damage. The first flag is an innocuous ox; the second follows Rabbi Meir. Whether innocuous or forewarned it pays full damage. -/
namespace Talmud.SamaritanOxGoresAJewishOx
open Catalog

def paragraph8 : List String := ["ת\"ר", "שור", "של", "ישראל", "שנגח", "שור", "של", "כותי", "פטור", "ושל", "כותי", "שנגח", "שור", "של", "ישראל", "תם", "משלם", "חצי", "נזק", "ומועד", "משלם", "נזק", "שלם"]
def paragraph9 : List String := ["ר\"מ", "אומר", "שור", "של", "ישראל", "שנגח", "שור", "של", "כותי", "פטור", "ושל", "כותי", "שנגח", "שור", "של", "ישראל", "בין", "תם", "בין", "מועד", "משלם", "נזק", "שלם"]

def words : List String := paragraph8 ++ paragraph9
abbrev fullDamage (innocuous meirView : Bool) := !innocuous || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["ר\"מ", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 8 = ["תם", "משלם", "חצי", "נזק", "ומועד", "משלם", "נזק", "שלם"]) ∧
    (fullDamage true false = false ∧ fullDamage false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 39).take 7 = ["בין", "תם", "בין", "מועד", "משלם", "נזק", "שלם"]) ∧
    (fullDamage t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SamaritanOxGoresAJewishOx
