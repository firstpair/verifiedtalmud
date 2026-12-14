import VerifiedTalmud.Catalog
/-! 74b:5. A true flag marks jars, in which wine is stored. A false flag marks the press, ladle and funnel. The Sages forbid both kinds. -/
namespace Talmud.WipingTheWinepress
open Catalog

def words : List String := ["ת\"ר", "הגת", "והמחץ", "והמשפך", "של", "עובדי", "כוכבים", "רבי", "מתיר", "בניגוב", "וחכמים", "אוסרין", "ומודה", "רבי", "בקנקנים", "של", "עובדי", "כוכבים", "שהן", "אסורין", "ומה", "הפרש", "בין", "זה", "לזה", "זה", "מכניסו", "בקיום", "וזה", "אין", "מכניסו", "בקיום", "ושל", "עץ", "ושל", "אבן", "ינגב", "ואם", "היו", "מזופפין", "אסורין"]

abbrev rabbiPermits (jar : Bool) := !jar
abbrev sagesPermit (_jar : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 2 = ["רבי", "מתיר"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 12).take 3 = ["ומודה", "רבי", "בקנקנים"]) ∧
    (rabbiPermits j = true ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 25).take 7 = ["זה", "מכניסו", "בקיום", "וזה", "אין", "מכניסו", "בקיום"]) ∧
    (rabbiPermits j ≠ sagesPermit j ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.WipingTheWinepress
