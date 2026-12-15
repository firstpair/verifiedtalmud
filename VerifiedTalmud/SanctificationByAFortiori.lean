import VerifiedTalmud.Catalog
/-! 32a:8. The first flag says the occasion requires immersion, the second that the lesser case, without immersion, already requires sanctification of hands and feet. Since the lesser case requires it, sanctification is required whatever the first flag. The abbreviation ר״א ברבי שמעון is read as Rabbi Elazar son of Rabbi Shimon, as the English has; there is no Rabbi Eliezer son of Rabbi Shimon. Where immersion is required, as for each change of garments on Yom Kippur, sanctification is required too. -/
namespace Talmud.SanctificationByAFortiori
open Catalog

def words : List String := ["ר\"א", "ברבי", "שמעון", "אומר", "ק\"ו", "ומה", "במקום", "שאין", "טעון", "טבילה", "טעון", "קידוש", "מקום", "שטעון", "טבילה", "אינו", "דין", "שטעון", "קידוש"]

abbrev requiresKiddush (needsImmersion lesserRequires : Bool) : Bool := lesserRequires || needsImmersion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 1).take 2 = ["ברבי", "שמעון"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 5).take 7 = ["ומה", "במקום", "שאין", "טעון", "טבילה", "טעון", "קידוש"]) ∧
    (requiresKiddush i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 12).take 7 = ["מקום", "שטעון", "טבילה", "אינו", "דין", "שטעון", "קידוש"]) ∧
    (requiresKiddush true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SanctificationByAFortiori
