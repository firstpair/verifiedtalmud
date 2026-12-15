import VerifiedTalmud.Catalog
/-! 105b:16. The first flag marks an angel speaking from Balaam’s mouth, the second a hook placed in his mouth. On the first view an angel spoke, so Balaam was not free to curse. The first view is introduced by the abbreviation ר"א, which this module does not name. The flags are as before. Rabbi Yonatan says it was a hook, which also left Balaam unable to say anything else; only with neither would he be free. Rabbi Yonatan here is the Amora, in an aggadic dispute; the catalog entry rabbi-yonatan currently covers both the Tanna and the Amora. -/
namespace Talmud.AngelOrHookInBalaamsMouth
open Catalog

def words : List String := ["(במדבר", "כג,", "ה)", "וישם", "דבר", "בפי", "בלעם", "ר\"א", "אומר", "מלאך", "ר'", "יונתן", "אמר", "חכה"]

abbrev freeToCurse (angel hook : Bool) : Bool := !angel && !hook

def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((words.drop 6).take 1 = ["בלעם"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 11).take 1 = ["יונתן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «balaam» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 3).take 4 = ["וישם", "דבר", "בפי", "בלעם"]) ∧
    (freeToCurse true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «balaam» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 11).take 3 = ["יונתן", "אמר", "חכה"]) ∧
    (freeToCurse a true = false ∧ freeToCurse false false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AngelOrHookInBalaamsMouth
