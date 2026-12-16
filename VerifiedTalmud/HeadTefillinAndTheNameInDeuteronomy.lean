import VerifiedTalmud.Catalog
/-! 6a:19. The citation speaks of the divine name being called upon the wearer. The concluding gloss specifically identifies the head tefillin. The verse places the nations’ seeing before their fearing. The two verbs differ by a single letter in this text. -/
namespace Talmud.HeadTefillinAndTheNameInDeuteronomy
open Catalog

def words : List String := ["ומנין", "שהתפילין", "עוז", "הם", "לישראל", "דכתי'", "(דברים", "כח,", "י)", "וראו", "כל", "עמי", "הארץ", "כי", "שם", "ה'", "נקרא", "עליך", "ויראו", "ממך", "ותניא", "ר'", "אליעזר", "הגדול", "אומר", "אלו", "תפילין", "שבראש"]

abbrev sign161 := (words.drop 14).take 4
abbrev reading161 := words.drop (words.length - 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 22).take 2 = ["אליעזר", "הגדול"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 5 = ["כי", "שם", "ה'", "נקרא", "עליך"] ∧
     (words.drop 22).take 6 = ["אליעזר", "הגדול", "אומר", "אלו", "תפילין", "שבראש"]) ∧
    (sign161 = ["שם","ה'","נקרא","עליך"] ∧ reading161 = ["אלו","תפילין","שבראש"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 4 = ["וראו", "כל", "עמי", "הארץ"] ∧
     (words.drop 18).take 2 = ["ויראו", "ממך"]) ∧
    (words[9]? = some "וראו" ∧ words[18]? = some "ויראו" ∧ "וראו".length + 1 = "ויראו".length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeadTefillinAndTheNameInDeuteronomy
