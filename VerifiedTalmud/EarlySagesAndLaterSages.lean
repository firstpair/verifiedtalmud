import VerifiedTalmud.Catalog
/-! 53a:18. In the first version the early Sages are Rabbi Akiva (ר״ע); in the second, Rabbi Elazar ben Shamua. The later Sage of the first version is the early Sage of the second: Rabbi Elazar ben Shamua. The later Sage of the second version, Rabbi Oshaya the Distinguished, is not modelled. -/
namespace Talmud.EarlySagesAndLaterSages
open Catalog

def words : List String := ["ראשונים", "ר\"ע", "אחרונים", "ר\"א", "בן", "שמוע", "איכא", "דאמרי", "ראשונים", "ר'", "אלעזר", "בן", "שמוע", "אחרונים", "ר'", "אושעיא", "בריבי", "ואנו", "כמלא", "נקב", "מחט", "סידקית"]

def earlier (secondVersion : Bool) : Person := if secondVersion then «rabbi-elazar-b-shamua» else «rabbi-akiva»
def laterFirstVersion : Person := «rabbi-elazar-b-shamua»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["ראשונים", "ר\"ע", "אחרונים"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 8).take 5 = ["ראשונים", "ר'", "אלעזר", "בן", "שמוע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 3 = ["ראשונים", "ר\"ע", "אחרונים"]) ∧
    (earlier false = «rabbi-akiva» ∧ earlier true = «rabbi-elazar-b-shamua») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 6).take 7 = ["איכא", "דאמרי", "ראשונים", "ר'", "אלעזר", "בן", "שמוע"]) ∧
    (laterFirstVersion = earlier true ∧ earlier false ≠ earlier true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EarlySagesAndLaterSages
