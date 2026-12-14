import VerifiedTalmud.Catalog
/-! 13b:16. The flags mark that answers came from those outside and that the Sages sat inside. The expelled Rabbi Meir and Rabbi Natan threw written answers into the hall. Rabbi Yose (the Tanna) said: Torah is outside and we are inside; the anomaly needs the Sages inside as well as the answers outside. -/
namespace Talmud.TorahOutsideAndWeInside
open Catalog

def words : List String := ["פקיד", "ואפקינהו", "מבי", "מדרשא", "הוו", "כתבי", "קושייתא", "[בפתקא]", "ושדו", "התם", "דהוה", "מיפריק", "מיפריק", "דלא", "הוו", "מיפריק", "כתבי", "פירוקי", "ושדו", "אמר", "להו", "רבי", "יוסי", "תורה", "מבחוץ", "ואנו", "מבפנים"]

abbrev anomaly (answersFromOutside sagesInside : Bool) : Bool := answersFromOutside && sagesInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 4 = ["אמר", "להו", "רבי", "יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 6 = ["דלא", "הוו", "מיפריק", "כתבי", "פירוקי", "ושדו"]) ∧
    (anomaly true true = true ∧ anomaly false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 23).take 4 = ["תורה", "מבחוץ", "ואנו", "מבפנים"]) ∧
    (anomaly t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TorahOutsideAndWeInside
