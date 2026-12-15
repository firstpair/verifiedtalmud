import VerifiedTalmud.Catalog
/-! 99a:10–11. Each widow may be his brother’s wife or his father’s brother’s wife, who is forbidden; so ḥalitza, not levirate marriage. The flags mark the two doubts. For them each widow is either a brother’s wife or a brother’s son’s wife, both permitted to him, so they may perform either. -/
namespace Talmud.MixedSonsOfMotherAndDaughterInLaw
open Catalog

def paragraph10 : List String := ["מתני׳", "האשה", "שנתערב", "ולדה", "בולד", "כלתה", "הגדילו", "התערובות", "ונשאו", "נשים", "ומתו", "בני", "הכלה", "חולצין", "ולא", "מייבמין", "שהוא", "ספק", "אשת", "אחיו", "ספק", "אשת", "אחי", "אביו", "בני"]
def paragraph11 : List String := ["הזקנה", "או", "חולצין", "או", "מייבמין", "שספק", "אשת", "אחיו", "ואשת", "בן", "אחיו"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayLevirate (doubtBrothersWife doubtUnclesWife : Bool) : Bool := !doubtUnclesWife

theorem textualCase (b : Bool) :
    ((words.drop 13).take 3 = ["חולצין", "ולא", "מייבמין"]) ∧
    (mayLevirate true true = false ∧ mayLevirate b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 26).take 4 = ["או", "חולצין", "או", "מייבמין"]) ∧
    (mayLevirate true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MixedSonsOfMotherAndDaughterInLaw
