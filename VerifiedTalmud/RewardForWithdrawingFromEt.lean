import VerifiedTalmud.Catalog
/-! 22b:10–11. The first flag marks expounding, the second withdrawing from it; the teacher claims reward for either. The baraita gives the teacher as Shimon HaAmmassoni and, in another version, Neḥemya HaAmmassoni, who has no catalog entry; the link to Shimon follows the first version. After the teacher withdrew from the verse, no one expounded it until Rabbi Akiva included Torah scholars. The other tanna in the Gemara does not expound et at all. -/
namespace Talmud.RewardForWithdrawingFromEt
open Catalog

def paragraph10 : List String := ["ואידך", "את", "לא", "דריש"]
def paragraph11 : List String := ["כדתניא", "שמעון", "העמסוני", "ואמרי", "לה", "נחמיה", "העמסוני", "היה", "דורש", "כל", "אתים", "שבתורה", "כיון", "שהגיע", "(דברים", "ו,", "יג)", "לאת", "ה'", "אלהיך", "תירא", "פירש", "אמרו", "לו", "תלמידיו", "רבי", "כל", "אתים", "שדרשת", "מה", "תהא", "עליהן", "אמר", "להם", "כשם", "שקבלתי", "שכר", "על", "הדרישה", "כך", "אני", "מקבל", "שכר", "על", "הפרישה", "עד", "שבא", "ר\"ע", "ודרש", "את", "ה'", "אלהיך", "תירא", "לרבות", "תלמידי", "חכמים"]

def words : List String := paragraph10 ++ paragraph11
abbrev rewarded (expounded withdrew : Bool) := expounded || withdrew
def fearVerseExpounder (teacherWithdrew akivaCame : Bool) : Option Person := if akivaCame then some «rabbi-akiva» else if teacherWithdrew then none else some «shimon-haamasoni»

def inPassage (p : Person) : Bool :=
  if p = «shimon-haamasoni» then decide ((words.drop 5).take 2 = ["שמעון", "העמסוני"]) else
  if p = «rabbi-akiva» then decide ((words.drop 51).take 2 = ["ר\"ע", "ודרש"]) else
  false

theorem textualCase (e w : Bool) :
    (inPassage «shimon-haamasoni» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 38).take 11 = ["כשם", "שקבלתי", "שכר", "על", "הדרישה", "כך", "אני", "מקבל", "שכר", "על", "הפרישה"]) ∧
    (rewarded true w = true ∧ rewarded e true = true ∧ rewarded false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

theorem consequence  :
    (inPassage «shimon-haamasoni» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["ואידך", "את", "לא", "דריש"]) ∧
    (fearVerseExpounder true false = none ∧ fearVerseExpounder true true = some «rabbi-akiva» ∧ fearVerseExpounder false false = some «shimon-haamasoni») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RewardForWithdrawingFromEt
