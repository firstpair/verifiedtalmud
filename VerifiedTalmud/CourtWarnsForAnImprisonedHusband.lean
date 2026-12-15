import VerifiedTalmud.Catalog
/-! 24a:8–9. The first flag marks a minor, the second one who is not a man. He may warn her concerning any man, even a close relative, but not concerning these. The flag marks Rabbi Yosei’s view. The Sages say it only disqualifies her from her marriage contract; Rabbi Yosei says she also drinks once he is released. -/
namespace Talmud.CourtWarnsForAnImprisonedHusband
open Catalog

def paragraph8 : List String := ["ע\"י", "כל", "עריות", "מקנין", "חוץ", "מן", "הקטן", "וממי", "שאינו", "איש"]
def paragraph9 : List String := ["ואלו", "שב\"ד", "מקנין", "להן", "מי", "שנתחרש", "בעלה", "או", "נשתטה", "או", "שהיה", "חבוש", "בבית", "האסורין", "לא", "להשקותה", "אמרו", "אלא", "לפוסלה", "מכתובתה", "ר'", "יוסי", "אומר", "אף", "להשקותה", "לכשיצא", "בעלה", "מבית", "האסורין", "ישקנה"]

def words : List String := paragraph8 ++ paragraph9
abbrev warnBarred (minor notMan : Bool) : Bool := minor || notMan
abbrev warningLeadsToDrinking (yose : Bool) : Bool := yose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 30).take 3 = ["ר'", "יוסי", "אומר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 6 = ["חוץ", "מן", "הקטן", "וממי", "שאינו", "איש"]) ∧
    (warnBarred true n = true ∧ warnBarred false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 2 = ["אף", "להשקותה"]) ∧
    (warningLeadsToDrinking y = y ∧ warnBarred false false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.CourtWarnsForAnImprisonedHusband
