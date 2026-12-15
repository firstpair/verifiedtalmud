import VerifiedTalmud.Catalog
/-! 83b:10–11. The first flag marks intercourse with a betrothed young woman, the second that it was on Yom Kippur. The laundryman and his son had done both, so he deserved death. The first flag marks that his suspicions proved correct, the second the a fortiori argument. If his doubts were right, all the more so his certainties, so he was assured that rot and worms would not rule over him. -/
namespace Talmud.RejoiceMyInnards
open Catalog

def paragraph10 : List String := ["לבתר", "דנח", "דעתיה", "אזל", "בתריה", "לפרוקיה", "ולא", "מצי", "קרי", "עליה", "(משלי", "כא,", "כג)", "שומר", "פיו", "ולשונו", "שומר", "מצרות", "נפשו", "זקפוהו", "קם", "תותי", "זקיפא", "וקא", "בכי", "אמרו", "ליה", "רבי", "אל", "ירע", "בעיניך", "שהוא", "ובנו", "בעלו", "נערה", "מאורסה", "ביום", "הכפורים"]
def paragraph11 : List String := ["הניח", "ידו", "על", "בני", "מעיו", "אמר", "שישו", "בני", "מעי", "שישו", "ומה", "ספיקות", "שלכם", "כך", "ודאית", "שלכם", "על", "אחת", "כמה", "וכמה", "מובטח", "אני", "בכם", "שאין", "רמה", "ותולעה", "שולטת", "בכם"]

def words : List String := paragraph10 ++ paragraph11
abbrev deservedDeath (betrothedMaiden yomKippur : Bool) : Bool := betrothedMaiden && yomKippur
abbrev certaintiesRight (doubtsRight aFortiori : Bool) : Bool := doubtsRight && aFortiori

theorem textualCase (y : Bool) :
    ((words.drop 31).take 7 = ["שהוא", "ובנו", "בעלו", "נערה", "מאורסה", "ביום", "הכפורים"]) ∧
    (deservedDeath true y = y ∧ deservedDeath false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a : Bool) :
    ((words.drop 61).take 5 = ["שאין", "רמה", "ותולעה", "שולטת", "בכם"]) ∧
    (certaintiesRight true a = a ∧ certaintiesRight false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RejoiceMyInnards
