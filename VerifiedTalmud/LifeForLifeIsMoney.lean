import VerifiedTalmud.Catalog
/-! 87b:10–11. The first flag says the ruling follows Rabbi, the second that the killer intended to strike someone else. Rabbi Yehuda HaNasi reads it as monetary payment; the Rabbis take it as the killer’s life. The number is the verse in Exodus 21. “Giving” in verse 22 is payment, and the same word in verse 23 is read the same way. -/
namespace Talmud.LifeForLifeIsMoney
open Catalog

def paragraph10 : List String := ["דיני", "נפשות", "בפלוגתא", "דרבי", "ורבנן", "דתניא", "רבי", "אומר", "(שמות", "כא,", "כג)", "ונתת", "נפש", "תחת", "נפש", "ממון"]
def paragraph11 : List String := ["אתה", "אומר", "ממון", "או", "אינו", "אלא", "נפש", "ממש", "נאמר", "נתינה", "למעלה", "ונאמר", "נתינה", "למטה", "מה", "להלן", "ממון", "אף", "כאן", "ממון"]

def words : List String := paragraph10 ++ paragraph11
abbrev penalty (followsRabbi intendedOther : Bool) : String := if followsRabbi && intendedOther then "money" else "life"
abbrev giving (verse : Nat) : String := if verse = 22 ∨ verse = 23 then "money" else "life"

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 3 = ["דתניא", "רבי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 5 = ["ונתת", "נפש", "תחת", "נפש", "ממון"]) ∧
    (penalty true true = "money" ∧ penalty false true = "life") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 24).take 6 = ["נאמר", "נתינה", "למעלה", "ונאמר", "נתינה", "למטה"]) ∧
    (giving 22 = giving 23 ∧ giving 23 = "money") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LifeForLifeIsMoney
