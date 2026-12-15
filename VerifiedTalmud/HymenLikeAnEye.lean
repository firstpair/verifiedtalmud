import VerifiedTalmud.Catalog
/-! 45a:7–8. The first flag marks that the hymen returns, the second that the intercourse was after three. If it returns, the blood is virginal. Like an eye that tears again and again, the hymen returns; it is said of a girl under three. -/
namespace Talmud.HymenLikeAnEye
open Catalog

def paragraph7 : List String := ["אלא", "נפקא", "מינה", "כגון", "שבעל", "בתוך", "ג'", "ומצא", "דם", "ובעל", "לאחר", "ג'", "ומצא", "דם", "אי", "אמרת", "מיזל", "אזלי", "ואתו", "האי", "דם", "בתולין", "הוא", "אלא", "אי", "אמרת", "אתצודי", "הוא", "דלא", "מתצדי", "אלא", "עד", "לאחר", "ג'", "האי", "דם", "נדה", "הוא", "מאי"]
def paragraph8 : List String := ["אמר", "רב", "חסדא", "ת\"ש", "פחות", "מכאן", "כנותן", "אצבע", "בעין", "למה", "לי", "למתני", "כנותן", "אצבע", "בעין", "לתני", "פחות", "מכאן", "ולא", "כלום", "מאי", "לאו", "הא", "קמ\"ל", "מה", "עין", "מדמעת", "וחוזרת", "ומדמעת", "אף", "בתולין", "מיזל", "אזלי", "ואתי"]

def words : List String := paragraph7 ++ paragraph8
abbrev virginal (returns afterThree : Bool) : Bool := returns || !afterThree
abbrev noted (likeEye : Bool) (age : Nat) : Bool := likeEye && decide (age < 3)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 41).take 1 = ["חסדא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 14).take 9 = ["אי", "אמרת", "מיזל", "אזלי", "ואתו", "האי", "דם", "בתולין", "הוא"]) ∧
    (virginal true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 43).take 5 = ["פחות", "מכאן", "כנותן", "אצבע", "בעין"]) ∧
    (noted true 2 = true ∧ noted true 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HymenLikeAnEye
