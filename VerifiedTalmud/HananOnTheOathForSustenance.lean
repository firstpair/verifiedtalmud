import VerifiedTalmud.Catalog
/-! 107a:6–7. The first flag marks Ḥanan’s view (otherwise that of the sons of the High Priests), the second an oath at the outset. Ḥanan says she swears at the end but not at the outset; the sons of the High Priests require both. Ḥanan of this mishna is taken to be Ḥanan ben Avishalom, the judge of decrees. The first flag marks his claim that he apportioned sustenance, the second that he was reported dead. Shmuel explains the rulings as cases where his death was reported; when he comes back and says he provided for her, he is believed and the estate does not pay. -/
namespace Talmud.HananOnTheOathForSustenance
open Catalog

def paragraph6 : List String := ["תנן", "מי", "שהלך", "למדינת", "הים", "ואשתו", "תובעת", "מזונות", "חנן", "אמר", "תשבע", "בסוף", "ולא", "תשבע", "בתחלה", "נחלקו", "עליו", "בני", "כהנים", "גדולים", "ואמרו", "תשבע", "בתחלה", "ובסוף", "עד", "כאן", "לא", "פליגי", "אלא", "לענין", "שבועה", "אבל", "מזוני", "יהבינן", "לה", "תרגמה", "שמואל", "בששמעו", "בו", "שמת"]
def paragraph7 : List String := ["תא", "שמע", "מי", "שהלך", "למדינת", "הים", "ואשתו", "תובעת", "מזונות", "בני", "כהנים", "גדולים", "אומרים", "תשבע", "חנן", "אומר", "לא", "תשבע", "ואם", "בא", "ואמר", "פסקתי", "לה", "מזונות", "נאמן"]

def words : List String := paragraph6 ++ paragraph7
abbrev oath (hanan atOutset : Bool) : Bool := !hanan || !atOutset
abbrev payFromEstate (claimedApportioned heardDead : Bool) : Bool := heardDead && !claimedApportioned

def inPassage (p : Person) : Bool :=
  if p = «chanan-ben-avshalom» then decide ((words.drop 8).take 2 = ["חנן", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 35).take 2 = ["תרגמה", "שמואל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «chanan-ben-avshalom» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 5 = ["תשבע", "בסוף", "ולא", "תשבע", "בתחלה"]) ∧
    (oath true true = false ∧ oath true false = true ∧ oath false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (h : Bool) :
    (inPassage «chanan-ben-avshalom» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 58).take 7 = ["ואם", "בא", "ואמר", "פסקתי", "לה", "מזונות", "נאמן"]) ∧
    (payFromEstate true h = false ∧ payFromEstate false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HananOnTheOathForSustenance
