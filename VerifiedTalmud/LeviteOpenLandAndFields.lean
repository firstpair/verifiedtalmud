import VerifiedTalmud.Catalog
/-! 27b:10. Rabbi Eliezer son of Rabbi Yose HaGelili gives one thousand cubits of open land. Beyond the thousand cubits come two thousand cubits of fields and vineyards, so both zones reach three thousand cubits from the city wall. -/
namespace Talmud.LeviteOpenLandAndFields
open Catalog

def words : List String := ["ר'", "אליעזר", "בנו", "של", "ר'", "יוסי", "הגלילי", "אומר", "אלף", "אמה", "מגרש", "ואלפים", "אמה", "שדות", "וכרמים"]

abbrev migrash : Nat := 1000
abbrev fields : Nat := 2000

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-r-yose-hagelili» then decide ((words.drop 1).take 3 = ["אליעזר", "בנו", "של"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     (words.drop 8).take 3 = ["אלף", "אמה", "מגרש"]) ∧
    (migrash = 1000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     (words.drop 11).take 4 = ["ואלפים", "אמה", "שדות", "וכרמים"]) ∧
    (migrash + fields = 3000 ∧ fields = 2 * migrash) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviteOpenLandAndFields
