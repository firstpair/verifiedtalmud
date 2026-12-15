import VerifiedTalmud.Catalog
/-! 15b:14–15. It is an honor for them: the people tell them they are worthy to pray for all. The first flag is leadership; the second worthiness. Rabbi Abba of Caesarea says one who is shamed by himself is not like one who is shamed by another. He has no catalog entry. The first flag is placement by another; the second placement by oneself. -/
namespace Talmud.AshesOnTheHeadOfTheNasi
open Catalog

def paragraph14 : List String := ["הא", "חשיבותא", "לדידהו", "דאמרי", "להו", "אתון", "חשיביתו", "למיבעי", "עלן", "רחמי", "אכ\"ע:"]
def paragraph15 : List String := ["(כל", "אחד", "ואחד", "(נוטל", "ונותן)", "בראשו", "אמר", "רב", "אדא)", "וכל", "אחד", "ואחד", "(נוטל", "ונותן)", "בראשו", "נשיא", "ואב", "בית", "דין", "נמי", "נשקלו", "אינהו", "ונינחו", "בראשייהו", "מאי", "שנא", "דשקיל", "איניש", "אחרינא", "ומנח", "להו", "אמר", "רבי", "אבא", "דמן", "קסרי", "אינו", "דומה", "מתבייש", "מעצמו"]

def words : List String := paragraph14 ++ paragraph15
abbrev leadsFirst (leader worthy : Bool) : Bool := leader && worthy
abbrev humbling (byOther selfPlaced : Bool) : Bool := byOther && !selfPlaced

theorem textualCase (w : Bool) :
    ((words.drop 5).take 5 = ["אתון", "חשיביתו", "למיבעי", "עלן", "רחמי"]) ∧
    (leadsFirst true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    ((words.drop 47).take 4 = ["אינו", "דומה", "מתבייש", "מעצמו"]) ∧
    (humbling true false = true ∧ humbling false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AshesOnTheHeadOfTheNasi
