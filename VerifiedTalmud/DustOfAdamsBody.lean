import VerifiedTalmud.Catalog
/-! 38b:1. Torso, head and limbs from three places. Rav Aḥa: from Akra De’agma. -/
namespace Talmud.DustOfAdamsBody
open Catalog

def words : List String := ["גופו", "מבבל", "וראשו", "מארץ", "ישראל", "ואבריו", "משאר", "ארצות", "עגבותיו", "א\"ר", "אחא", "מאקרא", "דאגמא"]

abbrev sources2555 : List (String × String) := [("torso","Babylonia"),("head","Land of Israel"),("limbs","other lands"),("buttocks","Akra De’agma")]

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 9).take 2 = ["א\"ר", "אחא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     (words.drop 0).take 8 = ["גופו", "מבבל", "וראשו", "מארץ", "ישראל", "ואבריו", "משאר", "ארצות"]) ∧
    (sources2555.lookup "head" = some "Land of Israel") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     (words.drop 8).take 5 = ["עגבותיו", "א\"ר", "אחא", "מאקרא", "דאגמא"]) ∧
    (sources2555.lookup "buttocks" = some "Akra De’agma" ∧ sources2555.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DustOfAdamsBody
