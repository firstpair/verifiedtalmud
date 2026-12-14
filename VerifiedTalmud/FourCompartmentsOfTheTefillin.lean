import VerifiedTalmud.Catalog
/-! 4b:12–13. Totafot is spelled twice in the singular and once in the plural: one plus one plus two. Rabbi Yishmael of the baraita is taken to be Rabbi Yishmael ben Elisha. Tat means two in the language of Katfei and pat means two in Afriki. -/
namespace Talmud.FourCompartmentsOfTheTefillin
open Catalog

def paragraph12 : List String := ["ודכולי", "עלמא", "יש", "אם", "למקרא", "והתניא", "(שמות", "יג,", "טז)", "לטטפת", "(דברים", "ו,", "ח)", "לטטפת", "(דברים", "יא,", "יח)", "לטוטפות", "הרי", "כאן", "ארבע", "דברי", "ר'", "ישמעאל"]
def paragraph13 : List String := ["ר\"ע", "אומר", "אינו", "צריך", "טט", "בכתפי", "שתים", "פת", "באפריקי", "שתים"]

def words : List String := paragraph12 ++ paragraph13
abbrev fromSpellings (singulars plurals : Nat) : Nat := singulars + 2 * plurals
abbrev fromLanguages (tat pat : Nat) : Nat := tat + pat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 21).take 3 = ["דברי", "ר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 24).take 2 = ["ר\"ע", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 3 = ["הרי", "כאן", "ארבע"]) ∧
    (fromSpellings 2 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 28).take 6 = ["טט", "בכתפי", "שתים", "פת", "באפריקי", "שתים"]) ∧
    (fromLanguages 2 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCompartmentsOfTheTefillin
