import VerifiedTalmud.Catalog
/-! 92a:8–9. The first flag marks a sin offering that is slaughtered, the second a bird offering. Reish Lakish (ר"ל) in the name of bar Kappara reads “shall be slaughtered”: the verse speaks of slaughtered sin offerings. The flags are as before. The baraita excludes the bird sin offering from laundering with “this”. -/
namespace Talmud.SinOfferingBloodOnTheGarment
open Catalog

def paragraph8 : List String := ["גמ׳", "דם", "חטאת", "(שמתה)", "כו'", "ואי", "תורה", "אחת", "לכל", "חטאות", "אפילו", "חטאת", "העוף", "נמי", "אלמה", "תניא", "יכול", "תהא", "דם", "חטאת", "העוף", "טעון", "כיבוס", "ת\"ל", "(ויקרא", "ו,", "יח)", "זאת"]
def paragraph9 : List String := ["אמר", "ר\"ל", "משום", "בר", "קפרא", "אמר", "קרא", "(ויקרא", "ו,", "יח)", "תשחט", "בנשחטות", "הכתוב", "מדבר"]

def words : List String := paragraph8 ++ paragraph9
abbrev requiresLaundering (slaughtered bird : Bool) : Bool := slaughtered && !bird

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 29).take 3 = ["ר\"ל", "משום", "בר"]) else
  if p = «bar-kappara» then decide ((words.drop 30).take 3 = ["משום", "בר", "קפרא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 38).take 4 = ["תשחט", "בנשחטות", "הכתוב", "מדבר"]) ∧
    (requiresLaundering s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 16).take 7 = ["יכול", "תהא", "דם", "חטאת", "העוף", "טעון", "כיבוס"]) ∧
    (requiresLaundering s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SinOfferingBloodOnTheGarment
