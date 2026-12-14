import VerifiedTalmud.Catalog
/-! 56a:15–16. The first flag marks past permitted eating, the second that the priestly sanctity still rests on her. Abaye answers Rabba that death removes it, as with an Israelite woman widowed from a priest. The first flag marks consummated marriage, the second a decree on account of betrothal by a deaf-mute. Rabbi Natan makes no such decree. -/
namespace Talmud.NatanAndTheDeafMutesWife
open Catalog

def paragraph15 : List String := ["מאי", "טעמא", "דרבי", "נתן", "אמר", "רבה", "הואיל", "שכבר", "אכלה", "א\"ל", "אביי", "אלא", "מעתה", "בת", "ישראל", "שניסת", "לכהן", "ומית", "ליה", "תיכול", "שכבר", "אכלה", "אלא", "כיון", "דמית", "ליה", "פקע", "ליה", "קדושתיה", "מינה", "הכא", "נמי", "כיון", "דמית", "ליה", "פקע", "קדושתיה", "מינה"]
def paragraph16 : List String := ["אלא", "אמר", "רב", "יוסף", "קסבר", "ר'", "נתן", "נשואי", "חרש", "מאכילין", "בתרומה", "ולא", "גזרינן", "נשואי", "חרש", "אטו", "קדושי", "חרש", "א\"ל", "אביי", "אי", "הכי", "נולד", "לה", "בן", "למה", "לי", "משום", "רבנן"]

def words : List String := paragraph15 ++ paragraph16
abbrev stillEats (ateBefore sanctityRemains : Bool) := ateBefore && sanctityRemains
abbrev natanPermits (married decreeFromBetrothal : Bool) := married && !decreeFromBetrothal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 1).take 3 = ["טעמא", "דרבי", "נתן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 3 = ["אמר", "רבה", "הואיל"]) else
  if p = «abaye» then decide ((words.drop 10).take 3 = ["אביי", "אלא", "מעתה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 39).take 4 = ["אמר", "רב", "יוסף", "קסבר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 23).take 7 = ["כיון", "דמית", "ליה", "פקע", "ליה", "קדושתיה", "מינה"]) ∧
    (stillEats a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 45).take 11 = ["נשואי", "חרש", "מאכילין", "בתרומה", "ולא", "גזרינן", "נשואי", "חרש", "אטו", "קדושי", "חרש"]) ∧
    (natanPermits true false = true ∧ natanPermits false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NatanAndTheDeafMutesWife
