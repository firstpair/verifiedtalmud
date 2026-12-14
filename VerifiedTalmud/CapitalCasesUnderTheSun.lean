import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34b:21. The first flag says the court sits by day, the second that the case is a capital one. “Hang them up before the Lord facing the sun” requires daylight for capital judgment. Claim 0 is that capital cases are judged by day, claim 1 that hoka’a is hanging. Rav Shimi bar Ḥiyya gives the first, Rav Ḥisda the second, from “we will hang them up unto the Lord in Gibeah of Saul”. -/
namespace Talmud.CapitalCasesUnderTheSun
open Catalog

def words : List String := ["דיני", "נפשות", "דנין", "ביום", "וכו':", "מנהני", "מילי", "אמר", "רב", "שימי", "בר", "חייא", "אמר", "קרא", "(במדבר", "כה,", "ד)", "והוקע", "אותם", "לה'", "נגד", "השמש", "א\"ר", "חסדא", "מניין", "להוקעה", "שהיא", "תלייה", "דכתיב", "(שמואל", "ב", "כא,", "ו)", "והוקענום", "לה'", "בגבעת", "שאול", "בחיר", "ה'"]

abbrev mayJudgeCapital (daytime capital : Bool) : Bool := daytime || !capital
abbrev derivedBy (claim : Nat) : Person := if claim = 0 then «rav-shimi-b-hiyya» else «rav-chisda»

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 7).take 5 = ["אמר", "רב", "שימי", "בר", "חייא"]) else
  if p = «rav-chisda» then decide ((words.drop 23).take 2 = ["חסדא", "מניין"]) else
  false

theorem textualCase  :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 17).take 5 = ["והוקע", "אותם", "לה'", "נגד", "השמש"]) ∧
    (mayJudgeCapital false true = false ∧ mayJudgeCapital true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 24).take 4 = ["מניין", "להוקעה", "שהיא", "תלייה"]) ∧
    (derivedBy 1 = «rav-chisda» ∧ derivedBy 0 = «rav-shimi-b-hiyya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CapitalCasesUnderTheSun
