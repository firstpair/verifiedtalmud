import VerifiedTalmud.Catalog
/-! 111b:9–10. The first flag marks the righteous, the second Jerusalem. “The city” of the verse is read as Jerusalem, so the righteous rise there. The first flag marks burial without covering, the second wheat. Wheat buried bare comes up in several layers; the righteous, buried clothed, rise clothed by an a fortiori inference. -/
namespace Talmud.RighteousRiseClothedLikeWheat
open Catalog

def paragraph9 : List String := ["א\"ר", "חייא", "בר", "יוסף", "עתידין", "צדיקים", "שמבצבצין", "ועולין", "בירושלים", "שנאמר", "(תהלים", "עב,", "טז)", "ויציצו", "מעיר", "כעשב", "הארץ", "ואין", "עיר", "אלא", "ירושלים", "שנאמר", "(מלכים", "ב", "יט,", "לד)", "וגנותי", "אל", "העיר", "הזאת"]
def paragraph10 : List String := ["וא\"ר", "חייא", "בר", "יוסף", "עתידים", "צדיקים", "שיעמדו", "במלבושיהן", "ק\"ו", "מחטה", "מה", "חטה", "שנקברה", "ערומה", "יוצאה", "בכמה", "לבושין", "צדיקים", "שנקברו", "בלבושיהן", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph9 ++ paragraph10
abbrev risesIn (righteous jerusalem : Bool) := righteous && jerusalem
abbrev risesClothed (buriedNaked isWheat : Bool) := isWheat || !buriedNaked

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 1).take 3 = ["חייא", "בר", "יוסף"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 4).take 5 = ["עתידין", "צדיקים", "שמבצבצין", "ועולין", "בירושלים"]) ∧
    (risesIn true j = j ∧ risesIn false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (n w : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 40).take 7 = ["מה", "חטה", "שנקברה", "ערומה", "יוצאה", "בכמה", "לבושין"]) ∧
    (risesClothed n true = true ∧ risesClothed false w = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

end Talmud.RighteousRiseClothedLikeWheat
