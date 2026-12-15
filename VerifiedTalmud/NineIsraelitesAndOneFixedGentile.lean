import VerifiedTalmud.Catalog
/-! 15a:13–15. There the majority are gentiles, and even half and half is exempt, since a doubt about life is decided leniently. Nine Jews with one gentile fixed among them: a fixed item counts as half and half, so the thrower is exempt; without it the majority would make him liable. -/
namespace Talmud.NineIsraelitesAndOneFixedGentile
open Catalog

def paragraph13 : List String := ["ומדאורייתא", "מנא", "לן", "אמר", "קרא", "(דברים", "יט,", "יא)", "וארב", "לו", "וקם", "עליו", "עד", "שיתכוין", "לו", "ורבנן", "אמרי", "דבי", "ר'", "ינאי", "פרט", "לזורק", "אבן", "לגו"]
def paragraph14 : List String := ["היכי", "דמי", "אילימא", "דאיכא", "תשעה", "כנענים", "ואחד", "ישראל", "ביניהם", "ותיפוק", "ליה", "דרובא", "כנענים", "נינהו", "אי", "נמי", "פלגא", "ופלגא", "ספק", "נפשות", "להקל"]
def paragraph15 : List String := ["לא", "צריכא", "דאיכא", "תשעה", "ישראלים", "וכנעני", "אחד", "ביניהם", "דהוה", "ליה", "כנעני", "קבוע", "וכל", "קבוע", "כמחצה", "על", "מחצה", "דמי"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev exempt (jews gentiles : Nat) (fixed : Bool) : Bool := fixed || decide (2 * gentiles ≥ jews + gentiles)

theorem textualCase  :
    ((words.drop 27).take 6 = ["דאיכא", "תשעה", "כנענים", "ואחד", "ישראל", "ביניהם"]) ∧
    (exempt 1 9 false = true ∧ exempt 5 5 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 47).take 6 = ["דאיכא", "תשעה", "ישראלים", "וכנעני", "אחד", "ביניהם"]) ∧
    (exempt 9 1 true = true ∧ exempt 9 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineIsraelitesAndOneFixedGentile
