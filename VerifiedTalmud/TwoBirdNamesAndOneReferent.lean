import VerifiedTalmud.Catalog
/-! 63b:3–4. Model Rabbi Yehuda HaNasi’s litigant as accepting only the local label for this single species. Fix the referent and vary only the local term. The reply distinguishes clarification here from adding an animal elsewhere. -/
namespace Talmud.TwoBirdNamesAndOneReferent
open Catalog

def paragraph3 : List String := ["וכי", "מאחר", "שאיה", "ודיה", "אחת", "היא", "למה", "ליה", "למיכתב", "איה", "ודיה", "כדתניא", "רבי", "אומר", "אקרא", "אני", "איה", "דיה", "למה", "נאמרה", "כדי", "שלא", "תתן", "פתחון", "פה", "לבעל", "דין", "לחלוק", "שלא", "תהא", "אתה", "קורא", "איה", "והוא", "קורא", "דיה", "אתה", "קורא", "דיה", "והוא", "קורא", "איה", "לכך", "כתב", "במשנה", "תורה", "(דברים", "יד,", "יג)", "והראה", "ואת", "האיה", "והדיה", "למינה"]
def paragraph4 : List String := ["מיתיבי", "למה", "נשנו", "בבהמה", "מפני", "השסועה", "ובעופות", "מפני", "הראה", "מאי", "לאו", "מדבהמה", "דהתם", "לאוסופי", "עופות", "נמי", "לאוסופי", "לא", "התם", "לאוסופי", "הכא", "לפרושי"]

def words : List String := paragraph3 ++ paragraph4
abbrev covered (ayya dayya localAyya : Bool) := if localAyya then ayya else dayya

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 12).take 1 = ["רבי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 9 = ["כדתניא", "רבי", "אומר", "אקרא", "אני", "איה", "דיה", "למה", "נאמרה"] ∧
     (words.drop 28).take 8 = ["שלא", "תהא", "אתה", "קורא", "איה", "והוא", "קורא", "דיה"]) ∧
    (¬ (covered a (!a) true = true ∧ covered a (!a) false = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (localName : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 36).take 6 = ["אתה", "קורא", "דיה", "והוא", "קורא", "איה"] ∧
     (words.drop 49).take 5 = ["והראה", "ואת", "האיה", "והדיה", "למינה"] ∧
     (words.drop 71).take 5 = ["לא", "התם", "לאוסופי", "הכא", "לפרושי"]) ∧
    (covered true true localName = true) := by
  refine ⟨by decide, ?_⟩
  cases localName <;> decide

end Talmud.TwoBirdNamesAndOneReferent
