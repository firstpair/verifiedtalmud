import VerifiedTalmud.Catalog
/-! 43b:7–9. The baraita follows Rabbi Shimon, who holds that fringes are a time-bound positive mitzva, from which women are exempt. ר"ש in this baraita is taken as Rabbi Shimon bar Yoḥai. Seeing leads to remembering, and remembering to doing; the chain needs both links. -/
namespace Talmud.SeeingLeadsToDoing
open Catalog

def paragraph7 : List String := ["תניא", "אידך", "וראיתם", "אותו", "וזכרתם", "את", "כל", "מצות", "ה'", "כיון", "שנתחייב", "אדם", "במצוה", "זו", "נתחייב", "בכל", "מצות", "כולן", "ור\"ש", "היא", "דאמר", "מצות", "עשה", "שהזמן", "גרמא", "היא"]
def paragraph8 : List String := ["תניא", "אידך", "וראיתם", "אותו", "וזכרתם", "את", "כל", "מצות", "ה'", "שקולה", "מצוה", "זו", "כנגד", "כל", "המצות", "כולן"]
def paragraph9 : List String := ["ותניא", "אידך", "וראיתם", "אותו", "וזכרתם", "ועשיתם", "ראיה", "מביאה", "לידי", "זכירה", "זכירה", "מביאה", "לידי", "עשיה", "ורשב\"י", "אומר", "כל", "הזריז", "במצוה", "זו", "זוכה", "ומקבל", "פני", "שכינה", "כתיב", "הכא", "וראיתם", "אותו", "וכתיב", "התם", "(דברים", "ו,", "יג)", "את", "ה'", "אלהיך", "תירא", "ואותו", "תעבוד"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev womanBound (timeBound positive : Bool) : Bool := !(timeBound && positive)
abbrev does (sees remembers : Bool) : Bool := sees && remembers

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 2 = ["ור\"ש", "היא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 5 = ["מצות", "עשה", "שהזמן", "גרמא", "היא"]) ∧
    (womanBound true true = false ∧ womanBound false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 48).take 4 = ["ראיה", "מביאה", "לידי", "זכירה"]) ∧
    (does true true = true ∧ does false r = false ∧ does s false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.SeeingLeadsToDoing
