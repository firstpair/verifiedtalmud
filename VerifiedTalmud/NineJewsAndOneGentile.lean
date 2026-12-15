import VerifiedTalmud.Catalog
/-! 44b:12–14. It excludes one who throws a stone into a crowd. Arguments: the number of gentiles and of Jews in the crowd. Nine Jews and one gentile: the gentile is fixed, and a fixed item is like half and half, so a doubt in capital cases is ruled leniently. -/
namespace Talmud.NineJewsAndOneGentile
open Catalog

def paragraph12 : List String := ["ורבנן", "האי", "וארב", "לו", "מאי", "עבדי", "ליה", "אמרי", "דבי", "רבי", "ינאי", "פרט", "לזורק", "אבן", "לגו"]
def paragraph13 : List String := ["היכי", "דמי", "אילימא", "דאיכא", "תשעה", "כנענים", "ואחד", "ישראל", "ביניהם", "תיפוק", "ליה", "דרובא", "כנענים", "נינהו", "אי", "נמי", "פלגא", "ופלגא", "ספק", "נפשות", "להקל"]
def paragraph14 : List String := ["לא", "צריכא", "דאיכא", "תשעה", "ישראלים", "ואחד", "כנעני", "דאע\"ג", "דרובא", "ישראלים", "נינהו", "כיון", "דאיכא", "חדא", "כנעני", "בינייהו", "הוי", "ליה", "קבוע", "וכל", "קבוע", "כמחצה", "על", "מחצה", "דמי", "וספק", "נפשות", "להקל"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev exempt (gentiles jews : Nat) : Bool := gentiles ≥ 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 9).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 11).take 4 = ["פרט", "לזורק", "אבן", "לגו"]) ∧
    (exempt 9 1 = true ∧ exempt 0 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 38).take 5 = ["דאיכא", "תשעה", "ישראלים", "ואחד", "כנעני"]) ∧
    (exempt 1 9 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineJewsAndOneGentile
