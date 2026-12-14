import VerifiedTalmud.Catalog
/-! 96b:11–14. Rava says not: he wants to acquire only what is permitted. The first flag is the husband; the second that he actually spent it. When he spends it, like one who spends consecrated money on non-sacred needs. -/
namespace Talmud.HusbandMisusesWhenHeSpends
open Catalog

def paragraph11 : List String := ["אמר", "רבא", "מאן", "לימעול", "לימעול", "בעל", "דהיתרא", "ניחא", "ליה", "דליקני", "איסורא", "לא", "ניחא", "ליה", "דליקני"]
def paragraph12 : List String := ["תימעול", "איהי", "דהיתרא", "נמי", "לא", "ניחא", "לה", "דליקני"]
def paragraph13 : List String := ["נימעלו", "בית", "דין", "כי", "עבדו", "רבנן", "תקנתא", "ואמרו", "בעל", "לוקח", "הוי", "להיתרא", "לאיסורא", "לא", "עביד", "רבנן", "תקנתא"]
def paragraph14 : List String := ["אלא", "אמר", "רבא", "בעל", "מעל", "לכשיוציא", "מידי", "דהוה", "אמוציא", "מעות", "הקדש", "לחולין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev misused (isHusband spent : Bool) := isHusband && spent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 40).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 13 = ["מאן", "לימעול", "לימעול", "בעל", "דהיתרא", "ניחא", "ליה", "דליקני", "איסורא", "לא", "ניחא", "ליה", "דליקני"]) ∧
    (misused h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 43).take 3 = ["בעל", "מעל", "לכשיוציא"]) ∧
    (misused true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HusbandMisusesWhenHeSpends
