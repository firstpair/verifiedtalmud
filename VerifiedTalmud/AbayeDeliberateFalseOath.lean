import VerifiedTalmud.Catalog
/-! 25b:15–18. The flag marks a deliberate false oath of testimony. The baraita makes deliberate and unwitting cases alike. Count liabilities for one oath. The reply allows one and excludes two. -/
namespace Talmud.AbayeDeliberateFalseOath
open Catalog

def paragraph15 : List String := ["ולאביי", "למאי", "הלכתא", "אפקיה", "רחמנא"]
def paragraph16 : List String := ["לכדתניא", "בכולן", "נאמר", "ונעלם", "וכאן", "לא", "נאמר", "ונעלם", "לחייב", "על", "המזיד", "כשוגג"]
def paragraph17 : List String := ["אמרו", "ליה", "רבנן", "לאביי", "אימא", "במזיד", "מיחייב", "חדא", "בשוגג", "מיחייב", "תרתי"]
def paragraph18 : List String := ["אמר", "להו", "לאו", "היינו", "דאמרי", "לאחת", "אחת", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "שתים", "ואי", "במזיד", "מי", "איכא", "תרתי"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev liableAlike (_deliberate : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 20).take 1 = ["לאביי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 4 = ["לחייב", "על", "המזיד", "כשוגג"]) ∧
    (liableAlike a = liableAlike b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 33).take 8 = ["לאחת", "אחת", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "שתים"]) ∧
    (n = 1 → n < 2 ∧ 0 < n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AbayeDeliberateFalseOath
