import VerifiedTalmud.Catalog
/-! 150a:9–10. The flags mark a naked person present, that the person is a gentile, and whether gentile flesh counts as nakedness. Before a naked Jew Shema is forbidden in any case. The verse calls Noah’s body “nakedness”, so gentile flesh counts as nakedness, and Shema is forbidden before a naked person of either kind. -/
namespace Talmud.GentileNakednessAndShema
open Catalog

def paragraph9 : List String := ["מאי", "איריא", "עכו\"ם", "אפי'", "ישראל", "נמי", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "ישראל", "דאסור", "אבל", "עכו\"ם", "כיון", "דכתיב", "ביה", "(יחזקאל", "כג,", "כ)", "אשר", "בשר", "חמורים", "בשרם", "אימא", "שפיר", "דמי", "קמ\"ל"]
def paragraph10 : List String := ["אימא", "הכי", "נמי", "אמר", "קרא", "(בראשית", "ט,", "כג)", "וערות", "אביהם", "לא", "ראו"]

def words : List String := paragraph9 ++ paragraph10
abbrev shemaForbidden (naked isGentile gentileNakedness : Bool) : Bool := naked && (!isGentile || gentileNakedness)

theorem textualCase (g : Bool) :
    ((words.drop 9).take 4 = ["לא", "מיבעיא", "ישראל", "דאסור"]) ∧
    (shemaForbidden true false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (i : Bool) :
    ((words.drop 37).take 4 = ["וערות", "אביהם", "לא", "ראו"]) ∧
    (shemaForbidden true i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GentileNakednessAndShema
