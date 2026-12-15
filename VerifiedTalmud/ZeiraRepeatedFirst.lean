import VerifiedTalmud.Catalog
/-! 4:1:3. Preserve the repetition literally. The passage gives no explicit noun after either occurrence of first. Count exact Hebrew forms after the attribution. The final verb differs from the repeated form. -/
namespace Talmud.ZeiraRepeatedFirst
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "זְעִירָא", "רִאשׁוֹנָה", "רִאשׁוֹנָה", "מִתְקַיְימִין."]

abbrev saying := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 6 = ["אָמַר", "רִבִּי", "זְעִירָא", "רִאשׁוֹנָה", "רִאשׁוֹנָה", "מִתְקַיְימִין."]) ∧
    (saying.take 1 = (saying.drop 1).take 1 ∧ saying.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 3 = ["רִאשׁוֹנָה", "רִאשׁוֹנָה", "מִתְקַיְימִין."]) ∧
    (saying.eraseDups.length = 2 ∧ saying.head? ≠ saying.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeiraRepeatedFirst
