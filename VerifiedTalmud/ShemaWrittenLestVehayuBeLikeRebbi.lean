import VerifiedTalmud.Catalog
/-! 17b:6–7. First flag: the Torah may be recited in any language; second: the verse writes “Shema”. On that view the word would seem redundant. First flag: “and they shall be” is read like Rebbi (Hebrew only); second: the verse writes “Shema”. Without “Shema” one would follow Rebbi; the word teaches any language. -/
namespace Talmud.ShemaWrittenLestVehayuBeLikeRebbi
open Catalog

def paragraph6 : List String := ["לימא", "קסברי", "רבנן", "כל", "התורה", "בלשון", "הקודש", "נאמרה", "דאי", "סלקא", "דעתך", "בכל", "לשון", "נאמרה", "למה", "לי", "למכתב", "שמע"]
def paragraph7 : List String := ["איצטריך", "סלקא", "דעתך", "אמינא", "והיו", "כרבי", "כתב", "רחמנא", "שמע"]

def words : List String := paragraph6 ++ paragraph7
abbrev redundant (torahAnyLanguage shemaWritten : Bool) : Bool := torahAnyLanguage && shemaWritten
abbrev hebrewOnly (vehayuLikeRebbi shemaWritten : Bool) : Bool := vehayuLikeRebbi && !shemaWritten

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 23).take 1 = ["כרבי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 4 = ["למה", "לי", "למכתב", "שמע"]) ∧
    (redundant true true = true ∧ redundant false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 19).take 5 = ["סלקא", "דעתך", "אמינא", "והיו", "כרבי"]) ∧
    (hebrewOnly true false = true ∧ hebrewOnly v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ShemaWrittenLestVehayuBeLikeRebbi
