import VerifiedTalmud.Catalog
/-! 63a:13. “In all your ways know Him.” The first flag marks one’s ways in general, the second a transgression. Rava: even for a matter of transgression one should know Him. -/
namespace Talmud.KnowHimInAllYourWays
open Catalog

def words : List String := ["דרש", "בר", "קפרא", "איזוהי", "פרשה", "קטנה", "שכל", "גופי", "תורה", "תלוין", "בה", "(משלי", "ג,", "ו)", "בכל", "דרכיך", "דעהו", "והוא", "יישר", "ארחותיך", "אמר", "רבא", "אפילו", "לדבר", "עבירה"]

abbrev knowHim (inAllWays transgression : Bool) : Bool := inAllWays

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 1).take 2 = ["בר", "קפרא"]) else
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 3 = ["בכל", "דרכיך", "דעהו"]) ∧
    (knowHim true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["אפילו", "לדבר", "עבירה"]) ∧
    (knowHim true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.KnowHimInAllYourWays
