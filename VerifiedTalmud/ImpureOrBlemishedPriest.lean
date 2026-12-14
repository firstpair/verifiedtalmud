import VerifiedTalmud.Catalog
/-! 105a:5–7. The flags record that unblemished priests are available and that the priest in question is blemished. Code 1 is the impure priest, the view Rav Ḥiyya bar Ashi reports from Rav; code 2 the blemished one, the view of Rabbi Elazar. -/
namespace Talmud.ImpureOrBlemishedPriest
open Catalog

def paragraph5 : List String := ["אמר", "רב", "הונא", "רב", "כהנא", "מסייע", "כהני", "דתני", "רב", "כהנא", "מתוך", "שנאמר", "(ויקרא", "כא,", "כג)", "אך", "אל", "הפרוכת", "לא", "יבא", "יכול", "לא", "יהו", "כהנים", "בעלי", "מומין", "נכנסין", "בין", "האולם", "ולמזבח", "לעשות", "ריקועי", "פחים"]
def paragraph6 : List String := ["תלמוד", "לומר", "אך", "חלק", "מצוה", "בתמימים", "אין", "שם", "תמימים", "נכנסין", "בעלי", "מומין", "מצוה", "בטהורין", "אין", "שם", "טהורין", "נכנסין", "טמאין", "אידי", "ואידי", "כהנים", "אין", "ישראלים", "לא"]
def paragraph7 : List String := ["איבעיא", "להו", "טמא", "ובעל", "מום", "איזו", "מהן", "נכנס", "רב", "חייא", "בר", "אשי", "אמר", "רב", "טמא", "נכנס", "דהא", "אישתרי", "בעבודת", "ציבור", "ר'", "אלעזר", "אומר", "בעל", "מום", "נכנס", "דהא", "אישתרי", "באכילת", "קדשים:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev enters (unblemishedAvailable blemished : Bool) := !blemished || !unblemishedAvailable
abbrev preferred (followsRav : Bool) : Nat := if followsRav then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 5 = ["אמר", "רב", "הונא", "רב", "כהנא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 66).take 7 = ["רב", "חייא", "בר", "אשי", "אמר", "רב", "טמא"]) else
  if p = «rav» then decide ((words.drop 70).take 4 = ["אמר", "רב", "טמא", "נכנס"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 78).take 5 = ["ר'", "אלעזר", "אומר", "בעל", "מום"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 39).take 6 = ["אין", "שם", "תמימים", "נכנסין", "בעלי", "מומין"]) ∧
    (enters true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 72).take 6 = ["טמא", "נכנס", "דהא", "אישתרי", "בעבודת", "ציבור"]) ∧
    (preferred true = 1 ∧ preferred false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureOrBlemishedPriest
