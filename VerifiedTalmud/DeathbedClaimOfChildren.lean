import VerifiedTalmud.Catalog
/-! 64a:15–16. The flag marks a statement that permits the widow. Rabbi believes him only to permit her; Rabbi Natan believes him also to forbid her. The flag marks a man who retracted his earlier statement at his death. Rava believes him because of the retraction; Abaye argues that he is all the more believed when he did not undermine his own earlier words. -/
namespace Talmud.DeathbedClaimOfChildren
open Catalog

def paragraph15 : List String := ["דתניא", "בשעת", "קידושין", "אמר", "יש", "לו", "בנים", "בשעת", "מיתה", "אמר", "אין", "לו", "בנים", "בשעת", "קידושין", "אמר", "אין", "לו", "אחים", "בשעת", "מיתה", "אמר", "יש", "לו", "אחים", "נאמן", "להתיר", "ואין", "נאמן", "לאסור", "דברי", "רבי", "ר'", "נתן", "אומר", "אף", "נאמן", "לאסור"]
def paragraph16 : List String := ["אמר", "רבא", "שאני", "התם", "כיון", "דבשעת", "מיתה", "קא", "הדר", "ביה", "אימא", "קושטא", "קאמר", "אמר", "ליה", "אביי", "ולאו", "כל", "דכן", "הוא", "השתא", "ומה", "התם", "דקא", "מרע", "ליה", "לדבוריה", "אמרת", "קושטא", "קאמר", "מתני'", "דלא", "קא", "מרע", "ליה", "לדבוריה", "לא", "כ\"ש"]

def words : List String := paragraph15 ++ paragraph16
abbrev credible (p : Person) (toPermit : Bool) : Bool := if p = «rabbi-natan-habavli» then true else toPermit
abbrev believedR (p : Person) (retracted : Bool) : Bool := if p = «rava» then retracted else true

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 30).take 2 = ["דברי", "רבי"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 33).take 5 = ["נתן", "אומר", "אף", "נאמן", "לאסור"]) else
  if p = «rava» then decide ((words.drop 38).take 4 = ["אמר", "רבא", "שאני", "התם"]) else
  if p = «abaye» then decide ((words.drop 51).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 25).take 5 = ["נאמן", "להתיר", "ואין", "נאמן", "לאסור"]) ∧
    (credible «rabi» t = t ∧ credible «rabbi-natan-habavli» t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 42).take 6 = ["כיון", "דבשעת", "מיתה", "קא", "הדר", "ביה"]) ∧
    (believedR «rava» r = r ∧ believedR «abaye» r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DeathbedClaimOfChildren
