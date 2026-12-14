import VerifiedTalmud.Catalog
/-! 6a:8. The first flag marks Rabbi Akiva’s view, the second that the blood was found long afterward; the Rabbis disagree only in that case. ר"ע is Rabbi Akiva. The first flag marks blood found merely afterward, the second found long afterward; when it was found merely afterward they concede. -/
namespace Talmud.RabbisConcedeToAkivaOnImmediateDiscovery
open Catalog

def words : List String := ["אמר", "להו", "רב", "חסדא", "אפילו", "תימרו", "רבנן", "ע\"כ", "לא", "פליגי", "רבנן", "עליה", "דר\"ע", "אלא", "באחר", "אחר", "אבל", "בחד", "אחר", "מודו", "ליה"]

abbrev retroactivelyImpure (followsAkiva longAfter : Bool) := followsAkiva || !longAfter
abbrev rabbisAgree (singleDelay doubleDelay : Bool) := singleDelay && !doubleDelay

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 4 = ["אמר", "להו", "רב", "חסדא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 11).take 2 = ["עליה", "דר\"ע"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 3 = ["אלא", "באחר", "אחר"]) ∧
    (retroactivelyImpure false l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 5 = ["אבל", "בחד", "אחר", "מודו", "ליה"]) ∧
    (rabbisAgree true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RabbisConcedeToAkivaOnImmediateDiscovery
