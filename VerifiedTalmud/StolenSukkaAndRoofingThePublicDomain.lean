import VerifiedTalmud.Catalog
/-! 31a:2. The first flag is Rabbi Eliezer’s view, the second that the sukka is stolen or roofed in the public domain. A sukka of one’s own is fit on every view. Rabbi Eliezer disqualifies the stolen sukka and the Sages declare it fit. The plain Rabbi Eliezer of the baraita is Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.StolenSukkaAndRoofingThePublicDomain
open Catalog

def words : List String := ["ת\"ר", "סוכה", "גזולה", "והמסכך", "ברשות", "הרבים", "ר'", "אליעזר", "פוסל", "וחכמים", "מכשירין"]

abbrev fit (eliezerView stolen : Bool) : Bool := !(eliezerView && stolen)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 1 = ["אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 5 = ["סוכה", "גזולה", "והמסכך", "ברשות", "הרבים"]) ∧
    (fit e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 4 = ["אליעזר", "פוסל", "וחכמים", "מכשירין"]) ∧
    (fit true s = !s ∧ fit false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StolenSukkaAndRoofingThePublicDomain
