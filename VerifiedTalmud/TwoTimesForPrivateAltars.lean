import VerifiedTalmud.Catalog
/-! 106a:17. Take the earlier punishment clause to cover an offering made during the ban when consecration also occurred under a ban. Dropping the second date test broadens its domain. For offerings brought during a prohibition, partition by whether consecration took place in a permitted period. The two classes are disjoint and cover precisely the offerings under discussion. -/
namespace Talmud.TwoTimesForPrivateAltars
open Catalog

def words : List String := ["אכתי", "מיבעי", "ליה", "לכדתניא", "עד", "כאן", "הוא", "מדבר", "בקדשים", "שהקדישן", "בשעת", "איסור", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"]
def context106ap16 : List String := ["אמר", "רבה", "קרי", "ביה", "ולא", "יזבחו", "וקרי", "ביה", "ולא", "עוד"]
def context106bp1 : List String := ["שהרי", "עונשן", "אמור", "(ויקרא", "יז,", "ד)", "ואל", "פתח", "אהל", "מועד", "אזהרה", "דכתיב", "(דברים", "יב,", "יג)", "השמר", "לך", "פן", "תעלה", "עולותיך"]
def context106bp2 : List String := ["מכאן", "ואילך", "בזבחים", "שהקדישן", "בשעת", "היתר", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"]


def earlierCase (consecratedDuringBan offeredDuringBan : Bool) :=
  consecratedDuringBan && offeredDuringBan
def laterCase (consecratedDuringBan offeredDuringBan : Bool) :=
  !consecratedDuringBan && offeredDuringBan

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context106ap16.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem limitOfEarlierCase (c o : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context106bp1.drop 0).take 3 = ["שהרי", "עונשן", "אמור"] ∧
     (words.drop 4).take 13 = ["עד", "כאן", "הוא", "מדבר", "בקדשים", "שהקדישן", "בשעת", "איסור", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"]) ∧
    (earlierCase c o ≠ o ↔ c = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

theorem differentPeriods (c o : Bool) :
    ((context106bp1.drop 0).take 3 = ["שהרי", "עונשן", "אמור"] ∧
     (context106bp2.drop 3).take 8 = ["שהקדישן", "בשעת", "היתר", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"] ∧
     (words.drop 9).take 8 = ["שהקדישן", "בשעת", "איסור", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"]) ∧
    ((earlierCase c o && laterCase c o) = false ∧ (earlierCase c o || laterCase c o) = o) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

end Talmud.TwoTimesForPrivateAltars
