import VerifiedTalmud.Catalog
/-! 10a:3–4. Model the particular declaration about the cow’s flesh in this proposed reading. The condition requires that the cow rise on its own. Keep the formulation fixed. Changing assistance affects only the school that accepts the formulation and only when the cow rises. -/
namespace Talmud.RamiCowCondition
open Catalog

def paragraph3 : List String := ["גמ׳", "פרה", "מי", "קא", "מישתעיא", "אמר", "רמי", "בר", "חמא", "הכא", "במאי", "עסקינן", "כגון", "שהיתה", "פרה", "רבוצה", "לפניו", "ואמר", "כסבורה", "פרה", "זו", "אינה", "עומדת", "הריני", "נזיר", "מבשרה", "אם", "עמדה", "מאליה", "ועמדה", "מאליה", "והלכו", "ב\"ש", "לשיטתן", "וב\"ה", "לשיטתן"]
def paragraph4 : List String := ["בית", "שמאי", "דאמרי", "מן", "הגרוגרות", "ומן", "הדבילה", "הוי", "נזיר", "הכא", "נמי", "כי", "אמר", "מבשרה", "הוי", "נזיר", "וב\"ה", "אומרים", "לא", "הוי", "נזיר"]

def words : List String := paragraph3 ++ paragraph4
abbrev triggered (rose unaided : Bool) := rose && unaided
abbrev vow (shammai rose unaided : Bool) := shammai && triggered rose unaided

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 6).take 1 = ["רמי"]) else
  false

theorem textualCase (rose unaided : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 5).take 4 = ["אמר", "רמי", "בר", "חמא"] ∧
     (words.drop 26).take 5 = ["אם", "עמדה", "מאליה", "ועמדה", "מאליה"]) ∧
    (vow true rose unaided ≠ vow false rose unaided ↔ rose = true ∧ unaided = true) := by
  refine ⟨by decide, ?_⟩
  cases rose <;> cases unaided <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 36).take 9 = ["בית", "שמאי", "דאמרי", "מן", "הגרוגרות", "ומן", "הדבילה", "הוי", "נזיר"] ∧
     (words.drop 52).take 5 = ["וב\"ה", "אומרים", "לא", "הוי", "נזיר"]) ∧
    (vow s r true ≠ vow s r false ↔ s = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.RamiCowCondition
