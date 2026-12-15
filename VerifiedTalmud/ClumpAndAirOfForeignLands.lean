import VerifiedTalmud.Catalog
/-! 15b:4–6. Outcomes are numbered: 0 pure, 1 held in abeyance, 2 burned. The first flag says we follow Rabbi Yosei (ben Ḥalafta), the second that the doubt arose in a private domain. Rabbi Yosei burns in the private domain, the Sages hold it in abeyance there, and in the public domain the teruma is pure for the Sages. Stages are numbered: 1 Yosei ben Yo’ezer and Yosei ben Yoḥanan, 2 the Sages of the eighty years, 3 Usha; outcomes as before, the flag says it is a clump rather than air. Abeyance for the clump and nothing for air at first; abeyance for both next; at Usha burning for the clump while air stayed as it was. -/
namespace Talmud.ClumpAndAirOfForeignLands
open Catalog

def paragraph4 : List String := ["ואכתי", "באושא", "גזור", "דתנן", "על", "ו'", "ספקות", "שורפין", "את", "התרומה", "על", "ספק", "בית", "הפרס", "ועל", "ספק", "עפר", "הבא", "מארץ", "העמים", "ועל", "ספק", "בגדי", "עם", "הארץ", "ועל", "ספק", "כלים", "הנמצאין", "ועל", "ספק", "הרוקין", "ועל", "ספק", "מי", "רגלי", "אדם", "שכנגד", "מי", "רגלי", "בהמה", "על", "ודאי", "מגען", "(ועל)", "ספק", "טומאתן", "שורפין", "את", "התרומה"]
def paragraph5 : List String := ["ר'", "יוסי", "אומר", "אף", "על", "ספק", "מגען", "ברה\"י", "שורפין", "וחכ\"א", "ברה\"י", "תולין", "ברה\"ר", "טהורין"]
def paragraph6 : List String := ["ואמר", "עולא", "אלו", "ו'", "ספיקות", "באושא", "התקינו", "אלא", "אתו", "אינהו", "גזור", "אגושא", "לתלות", "ואאוירא", "ולא", "כלום", "ואתו", "רבנן", "דשמנים", "שנה", "גזור", "אידי", "ואידי", "לתלות", "ואתו", "באושא", "גזור", "אגושא", "לשרוף", "ואאוירא", "כדקאי", "קאי:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev doubtfulTouch (yoseiView privateDomain : Bool) : Nat := if !privateDomain then 0 else if yoseiView then 2 else 1
abbrev decree (stage : Nat) (clump : Bool) : Nat := if stage = 1 then (if clump then 1 else 0) else if stage = 2 then 1 else (if clump then 2 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 50).take 4 = ["ר'", "יוסי", "אומר", "אף"]) else
  if p = «ulla» then decide ((words.drop 64).take 2 = ["ואמר", "עולא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 53).take 6 = ["אף", "על", "ספק", "מגען", "ברה\"י", "שורפין"]) ∧
    (doubtfulTouch true true = 2 ∧ doubtfulTouch false true = 1 ∧ doubtfulTouch false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 66).take 5 = ["אלו", "ו'", "ספיקות", "באושא", "התקינו"]) ∧
    (decree 1 true = 1 ∧ decree 1 false = 0 ∧ decree 2 c = 1 ∧ decree 3 true = 2 ∧ decree 3 false = 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ClumpAndAirOfForeignLands
