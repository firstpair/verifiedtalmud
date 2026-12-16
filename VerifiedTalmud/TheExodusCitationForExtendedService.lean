import VerifiedTalmud.Catalog
/-! 21b:3. The first three words form the lemma. A citation formula and the reference to Exodus 21:6 intervene before the quoted verse. The verb at the beginning of the citation shares the root of the two forms surrounding the acquisition verb in the heading. The final abbreviation marks the omitted continuation. -/
namespace Talmud.TheExodusCitationForExtendedService
open Catalog

def words : List String := ["והנרצע", "נקנה", "ברציעה:", "דכתיב", "(שמות", "כא,", "ו)", "ורצע", "אדוניו", "את", "אזנו", "במרצע", "וגו':"]

abbrev heading174 := words.take 3
abbrev verse174 := words.drop 7

theorem textualCase  :
    ((words.drop 0).take 3 = ["והנרצע", "נקנה", "ברציעה:"] ∧
     (words.drop 3).take 4 = ["דכתיב", "(שמות", "כא,", "ו)"]) ∧
    (heading174 = ["והנרצע","נקנה","ברציעה:"] ∧ (words.drop 3).take 4 = ["דכתיב","(שמות","כא,","ו)"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["ורצע", "אדוניו", "את", "אזנו", "במרצע", "וגו':"]) ∧
    (verse174.head? = some "ורצע" ∧ verse174.getLast? = some "וגו':" ∧ heading174[1]? = some "נקנה") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheExodusCitationForExtendedService
