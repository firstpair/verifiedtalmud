import VerifiedTalmud.Catalog
/-! 4b:10. Rabbi Ammi wept at two verses (Lamentations and Zephaniah), Rabbi Assi at one (Amos). The first flag marks that all this is demanded, the second that the outcome is certain. Each verse ends with “perhaps”. -/
namespace Talmud.AllThisAndOnlyPerhaps
open Catalog

def words : List String := ["רבי", "אמי", "כי", "מטי", "להאי", "קרא", "בכי", "(איכה", "ג,", "כט)", "יתן", "בעפר", "פיהו", "אולי", "יש", "תקוה", "אמר", "כולי", "האי", "ואולי", "רבי", "אמי", "כי", "מטי", "להאי", "קרא", "בכי", "(צפניה", "ב,", "ג)", "בקשו", "צדק", "בקשו", "ענוה", "אולי", "תסתרו", "ביום", "אף", "ה'", "אמר", "כולי", "האי", "ואולי", "רבי", "אסי", "כי", "מטי", "להאי", "קרא", "בכי", "(עמוס", "ה,", "טו)", "שנאו", "רע", "ואהבו", "טוב", "והציגו", "בשער", "משפט", "אולי", "יחנן", "ה'", "[אלהי]", "צבאות", "כולי", "האי", "ואולי"]

abbrev verses (ami assi : Nat) : Nat := ami + assi
abbrev onlyPerhaps (allThis certain : Bool) : Bool := allThis && !certain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["רבי", "אמי", "כי"]) else
  if p = «rabbi-assi» then decide ((words.drop 43).take 3 = ["רבי", "אסי", "כי"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 0).take 7 = ["רבי", "אמי", "כי", "מטי", "להאי", "קרא", "בכי"]) ∧
    (a = 2 → verses a 1 = 3) := by
  refine ⟨by decide, ?_⟩
  unfold verses
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 17).take 3 = ["כולי", "האי", "ואולי"]) ∧
    (onlyPerhaps true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AllThisAndOnlyPerhaps
