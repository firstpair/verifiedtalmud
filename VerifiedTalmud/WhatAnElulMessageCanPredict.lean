import VerifiedTalmud.Catalog
/-! 19b:4. Measure elapsed days from the start of Elul and keep the Tishrei festival offset fixed. Compare a short month with a full month. Model the question about redundancy. The earlier announcement fixes the start of Elul. The calculation also requires agreement about its length. -/
namespace Talmud.WhatAnElulMessageCanPredict
open Catalog

def words : List String := ["על", "אלול", "מפני", "ר\"ה", "ועל", "תשרי", "מפני", "תקנת", "המועדות:", "כיון", "דנפקי", "להו", "אאלול", "אתשרי", "למה", "להו"]

abbrev festival1324 (elul length offset : Nat) := elul + length + offset

theorem textualCase (e f : Nat) :
    ((words.drop 0).take 9 = ["על", "אלול", "מפני", "ר\"ה", "ועל", "תשרי", "מפני", "תקנת", "המועדות:"]) ∧
    (festival1324 e 30 f = festival1324 e 29 f + 1) := by
  refine ⟨by decide, ?_⟩
  unfold festival1324
  omega

theorem consequence (e a b f : Nat) :
    ((words.drop 9).take 7 = ["כיון", "דנפקי", "להו", "אאלול", "אתשרי", "למה", "להו"]) ∧
    (festival1324 e a f = festival1324 e b f ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold festival1324
  omega

end Talmud.WhatAnElulMessageCanPredict
