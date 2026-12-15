import VerifiedTalmud.Catalog
/-! 99a:1. Separate Abbahu from the book cited in response to the charge of cursing. Compare the closing clauses as text without assigning a date to the event. -/
namespace Talmud.AbbahusReplyAndTheTwoSubjectsOfIsaiah
open Catalog

def words : List String := ["והיינו", "דא\"ל", "ההוא", "מינא", "לרבי", "אבהו", "אימתי", "אתי", "משיח", "א\"ל", "לכי", "חפי", "להו", "חשוכא", "להנהו", "אינשי", "א\"ל", "מילט", "קא", "לייטת", "לי", "א\"ל", "קרא", "כתיב", "(ישעיהו", "ס,", "ב)", "כי", "הנה", "החשך", "יכסה", "ארץ", "וערפל", "לאומים", "ועליך", "יזרח", "ה'", "וכבודו", "עליך", "יראה"]

abbrev citation := («rabbi-abahu»,«isaiah»)
abbrev lastClause := words.reverse.take 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 1 = ["אבהו"]) else
  if p = «isaiah» then decide ((words.drop 24).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 4).take 5 = ["לרבי", "אבהו", "אימתי", "אתי", "משיח"] ∧
     (words.drop 21).take 6 = ["א\"ל", "קרא", "כתיב", "(ישעיהו", "ס,", "ב)"]) ∧
    (citation = («rabbi-abahu»,«isaiah») ∧ «rabbi-abahu» ≠ «isaiah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 27).take 7 = ["כי", "הנה", "החשך", "יכסה", "ארץ", "וערפל", "לאומים"] ∧
     (words.drop 34).take 6 = ["ועליך", "יזרח", "ה'", "וכבודו", "עליך", "יראה"]) ∧
    (lastClause.reverse.take 3 = ["לאומים","ועליך","יזרח"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbahusReplyAndTheTwoSubjectsOfIsaiah
