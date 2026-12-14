import VerifiedTalmud.Catalog
/-! 29b:11–12. Two large spoonfuls, said Rav Aḥa bar Pineḥas, who has no catalog entry. The first flag marks eating them, the second a troubled heart, which they relieve. -/
namespace Talmud.ShetitaAndKisaneiForTheEruv
open Catalog

def paragraph11 : List String := ["שתיתא", "אמר", "רב", "אחא", "בר", "פנחס", "תרי", "שרגושי", "כיסאני", "אמר", "אביי", "תרי", "בוני", "דפומבדיתא"]
def paragraph12 : List String := ["אמר", "אביי", "אמרה", "לי", "אם", "הני", "כסאני", "מעלו", "לליבא", "ומבטלי", "מחשבתא"]

def words : List String := paragraph11 ++ paragraph12
abbrev enoughShetita (spoonfuls : Nat) : Prop := 2 ≤ spoonfuls
abbrev kisaneiHelps (eaten heartTroubled : Bool) := eaten && heartTroubled

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 3 = ["אמר", "אביי", "תרי"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 3 = ["תרי", "שרגושי", "כיסאני"]) ∧
    (s = 2 → enoughShetita s) := by
  refine ⟨by decide, ?_⟩
  unfold enoughShetita
  omega

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 4 = ["מעלו", "לליבא", "ומבטלי", "מחשבתא"]) ∧
    (kisaneiHelps true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ShetitaAndKisaneiForTheEruv
