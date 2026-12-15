import VerifiedTalmud.Catalog
/-! 11b:16–17. The flags mark libations that reached the bottom of the drainpipes and sanctity by Torah law. This version sets the mishna where the libations stopped between ramp and altar, so there is no misuse whatever the sanctity. Rabbi Elazar bar Rabbi Tzadok is left unnamed: the catalog has two identical entries for him that cannot yet be told apart. The Sages answer that even libations at the bottom of the drains are not consecrated by Torah law; burning them is rabbinic and the verse is only a support. Without Torah sanctity there is no misuse wherever the wine lies. -/
namespace Talmud.CongealedLibationsInTheDrains
open Catalog

def paragraph16 : List String := ["איכא", "דאמרי", "לימא", "מתני'", "כר'", "אלעזר", "בר", "ר'", "צדוק", "דאי", "קלט"]
def paragraph17 : List String := ["אמרי", "לא", "ומדרבנן", "והא", "קרא", "קנסיב", "לה", "אסמכתא"]

def words : List String := paragraph16 ++ paragraph17
abbrev misuse (reachedDrainBottom torahSanctity : Bool) : Bool := reachedDrainBottom && torahSanctity

theorem textualCase (t : Bool) :
    ((words.drop 0).take 3 = ["איכא", "דאמרי", "לימא"]) ∧
    (misuse false t = false ∧ misuse true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    ((words.drop 14).take 5 = ["והא", "קרא", "קנסיב", "לה", "אסמכתא"]) ∧
    (misuse r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CongealedLibationsInTheDrains
