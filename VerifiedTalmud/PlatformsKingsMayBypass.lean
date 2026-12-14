import VerifiedTalmud.Catalog
/-! 53b:14–15. The flags mark that the idol stands on the platform only when kings pass and that kings may take another road. The first reason alone does not permit the platform. With the second flag added, kings may bypass the platform, so it is never set apart for the idol and stays permitted. -/
namespace Talmud.PlatformsKingsMayBypass
open Catalog

def paragraph14 : List String := ["בימוסיאות", "של", "מלכים", "הרי", "אלו", "מותרות:", "וכי", "מפני", "שמעמידין", "אותה", "בשעה", "שהמלכים", "עוברין", "מותרין"]
def paragraph15 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "ה\"ק", "מפני", "שמעמידין", "אותן", "בשעה", "שהמלכים", "עוברין", "ומלכים", "מניחין", "דרך", "זו", "והולכין", "בדרך", "אחרת"]

def words : List String := paragraph14 ++ paragraph15
abbrev platformPermitted (onlyWhenPassing kingsMaySkip : Bool) : Bool := onlyWhenPassing && kingsMaySkip

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 14).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 4 = ["אמר", "רבי", "יוחנן", "ה\"ק"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["וכי", "מפני", "שמעמידין", "אותה", "בשעה"]) ∧
    (platformPermitted o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o k : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 5 = ["ומלכים", "מניחין", "דרך", "זו", "והולכין"]) ∧
    (platformPermitted o k = true ↔ o = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases k <;> decide

end Talmud.PlatformsKingsMayBypass
