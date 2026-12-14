import VerifiedTalmud.Catalog
/-! 18a:6–7. Number the days of the month. If the first seven days were cancelled, the next day is still prohibited as the start of the second period. -/
namespace Talmud.EighthAndNinthOfNisan
open Catalog

def paragraph6 : List String := ["אמר", "מר", "מתמניא", "ביה", "ועד", "סוף", "מועדא", "איתותב", "חגא", "דשבועיא", "דלא", "למיספד", "למה", "לי", "למימר", "מתמניא", "ביה", "לימא", "מתשעה", "ביה", "ותמניא", "גופיה", "אסור", "דה\"ל", "יומא", "דאיתוקם", "ביה", "תמידא"]
def paragraph7 : List String := ["כיון", "דאילו", "מקלע", "(ליה)", "מילתא", "ובטליניה", "לשבעה", "תמניא", "גופיה", "אסור", "דה\"ל", "יומא", "קמא", "דאיתותב", "ביה", "חגא", "דשבועיא"]

def words : List String := paragraph6 ++ paragraph7


theorem textualCase (e n : Nat) :
    ((words.drop 2).take 2 = ["מתמניא", "ביה"] ∧
     (words.drop 17).take 3 = ["לימא", "מתשעה", "ביה"]) ∧
    (e = 8 → n = 9 → n = e + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Nat) :
    ((words.drop 33).take 5 = ["ובטליניה", "לשבעה", "תמניא", "גופיה", "אסור"]) ∧
    (s = 7 → s + 1 = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EighthAndNinthOfNisan
