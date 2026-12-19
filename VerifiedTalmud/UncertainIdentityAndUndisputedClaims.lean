import VerifiedTalmud.Catalog
/-! 99b:1–6. After mutual emancipation each man could still be a priest or an ordinary Israelite. Require permission in both possibilities to act and entitlement in both to compel transfer. Thus the priestly marriage restriction remains and neither uncertain side can demand the gifts. In the separate mixture of sons Rav Pappa reads “certain” as a description of identified parentage. With the brother’s identity unresolved, the possible outside marriage is blocked until release. Here certainty means a known absence of any competing bond. -/
namespace Talmud.UncertainIdentityAndUndisputedClaims
open Catalog

def paragraph1 : List String := ["ואינן", "מטמאין", "למתים", "ואינן", "נושאין", "נשים", "בין", "כשרות", "בין", "פסולות", "הגדילו", "התערובות", "ושחררו", "זה", "את", "זה", "נושאין", "נשים", "ראויות", "לכהונה"]
def paragraph2 : List String := ["ואינן", "מטמאין", "למתים", "ואם", "נטמאו", "אינן", "סופגין", "הארבעים", "ואינן", "אוכלין", "בתרומה", "ואם", "אכלו", "אינן", "משלמין", "קרן", "וחומש", "ואינן", "חולקין", "על", "הגורן", "ומוכרין", "את", "התרומה", "והדמים", "שלהן"]
def paragraph3 : List String := ["ואינן", "חולקין", "בקדשי", "המקדש", "ואין", "נותנים", "להם", "קדשים", "ואין", "מוציאין", "שלהם", "מידיהם"]
def paragraph4 : List String := ["ופטורין", "מן", "הזרוע", "ומן", "הלחיים", "ומן", "הקיבה", "ובכורו", "יהא", "רועה", "עד", "שיסתאב", "ונותנין", "עליו", "חומרי", "כהנים", "וחומרי", "ישראלים:"]
def paragraph5 : List String := ["גמ׳", "מתו", "הכשרים", "וכו':", "אלא", "הנך", "משום", "דאיערוב", "להו", "הוו", "להו", "פסולין", "א\"ר", "פפא", "אימא", "ומתו", "הודאין:"]
def paragraph6 : List String := ["לבני", "הכלה", "אחד", "חולץ", "וכו':", "דוקא", "מיחלץ", "והדר", "יבומי", "אבל", "יבומי", "ברישא", "לא", "דקפגע", "ביבמה", "לשוק:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
def context99ap13 : List String := ["כהנת", "שנתערב", "ולדה", "בולד", "שפחתה", "הרי", "אלו", "אוכלים", "בתרומה", "וחולקין", "חלק", "אחד", "בגורן"]
def context99bp5 : List String := ["גמ׳", "מתו", "הכשרים", "וכו':", "אלא", "הנך", "משום", "דאיערוב", "להו", "הוו", "להו", "פסולין", "א\"ר", "פפא", "אימא", "ומתו", "הודאין:"]
def eitherWorld (priest ordinary : Bool) := priest && ordinary
def proceed (knownPrior released : Bool) := knownPrior || released
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context99bp5.drop 13).take 1 = ["פפא"]) else
  false

theorem textualCase (u : Bool) :
    ((words.drop 12).take 4 = ["ושחררו", "זה", "את", "זה"] ∧
     (words.drop 23).take 5 = ["ואם", "נטמאו", "אינן", "סופגין", "הארבעים"] ∧
     (words.drop 54).take 4 = ["ואין", "מוציאין", "שלהם", "מידיהם"] ∧
     (words.drop 72).take 4 = ["חומרי", "כהנים", "וחומרי", "ישראלים:"]) ∧
    (((context99ap13.drop 0).take 5 = ["כהנת", "שנתערב", "ולדה", "בולד", "שפחתה"]) ∧ (eitherWorld true u = u ∧ eitherWorld false u = false ∧ eitherWorld u false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 90).take 3 = ["אימא", "ומתו", "הודאין:"] ∧
     (words.drop 98).take 4 = ["דוקא", "מיחלץ", "והדר", "יבומי"] ∧
     (words.drop 106).take 3 = ["דקפגע", "ביבמה", "לשוק:"]) ∧
    (proceed false r = r ∧ proceed true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.UncertainIdentityAndUndisputedClaims
