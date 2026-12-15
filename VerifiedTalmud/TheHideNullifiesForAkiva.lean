import VerifiedTalmud.Catalog
/-! 122a:9. The flags mark Rabbi Akiva’s view and that a knife left it. For Rabbi Akiva the hide nullifies in either case. The flag marks a knife. Because the hide nullifies the flesh; without his view only a knife cut would. -/
namespace Talmud.TheHideNullifiesForAkiva
open Catalog

def words : List String := ["קמ\"ל", "טעמא", "דר\"ע", "מפני", "שהעור", "מבטלן", "ל\"ש", "פלט", "חיה", "ול\"ש", "פלט", "סכין", "כדקתני", "סיפא", "מפני", "מה", "ר\"ע", "מטהר", "בעור", "מפני", "שהעור", "מבטלן:"]

abbrev nullifies (akiva knife : Bool) : Bool := akiva || knife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 16).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 6 = ["ל\"ש", "פלט", "חיה", "ול\"ש", "פלט", "סכין"]) ∧
    (nullifies true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 5 = ["מפני", "מה", "ר\"ע", "מטהר", "בעור"]) ∧
    (nullifies false k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheHideNullifiesForAkiva
