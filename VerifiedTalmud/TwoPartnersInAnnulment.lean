import VerifiedTalmud.Catalog
/-! 67a:1–2, 67a:3–4, 67a:6. For a betrothed young woman, allow two compatible annulments. The two readings differ precisely if one party alone acts. Use compatibility to require the two acts to be capable of operating together. Merely removing the ratification does not turn the earlier act into one given in that setting. Even a fresh second act cannot supply the missing first act. In the exchange about Rabba’s derivation, restrict a married man’s sole authority to vows made during marriage. Compare with an unrestricted grant in marriage. -/
namespace Talmud.TwoPartnersInAnnulment
open Catalog

def paragraph1 : List String := ["הפר", "האב", "ולא", "הפר", "הבעל", "הפר", "הבעל", "ולא", "הפר", "האב", "אינו", "מופר", "ואין", "צריך", "לומר", "שקיים", "אחד", "מהן:"]
def paragraph2 : List String := ["גמ׳", "היינו", "רישא", "אביה", "ובעלה", "מפירין", "נדריה", "מהו", "דתימא", "או", "אביה", "או", "בעלה", "קתני", "קמ\"ל"]
def paragraph3 : List String := ["ואין", "צריך", "לומר", "שקיים", "אחד", "מהן", "למה", "לי", "למיתנא", "השתא", "יש", "לומר", "הפר", "זה", "בלא", "זה", "ולא", "כלום", "קיים", "אחד", "מהן", "למה", "לי", "צריכא", "למיתני"]
def paragraph4 : List String := ["כי", "איצטריך", "ליה", "כגון", "דהפר", "אחד", "מהן", "וקיים", "אחד", "וחזר", "המקיים", "ונשאל", "על", "הקמתו", "מהו", "דתימא", "מאי", "דאוקי", "הא", "עקריה", "קמ\"ל", "דמפירין", "שניהם", "בבת", "אחת"]
def paragraph6 : List String := ["אי", "משום", "נשואה", "קרא", "אחרינא", "כתיב", "(במדבר", "ל,", "יא)", "ואם", "בית", "אישה", "נדרה", "אימא", "תרוייהו", "בנשואה", "וכי", "תימא", "תרי", "קראי", "בנשואה", "למה", "לי", "למימר", "שאין", "הבעל", "מיפר", "בקודמין"]
def context66bp10 : List String := ["מתני׳", "נערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה"]
def context67ap5 : List String := ["ונערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה", "מנלן", "אמר", "רבה", "אמר", "קרא", "(במדבר", "ל,", "ז)", "ואם", "היו", "תהיה", "לאיש", "ונדריה", "עליה", "מכאן", "לנערה", "המאורסה", "שאביה", "ובעלה", "מפירין", "נדריה", "אימא", "האי", "קרא", "בנשואה", "כתיב"]
def context67bp1 : List String := ["ולאו", "ממילא", "שמעת", "מינה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph6

def joint (father betrothed compatible : Bool) := father && betrothed && compatible
def husbandAlone (married prior : Bool) := married && !prior

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context67ap5.drop 7).take 2 = ["אמר", "רבה"]) else
  false

theorem conjunction (f b : Bool) :
    ((context66bp10.drop 1).take 6 = ["נערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה"] ∧
     (words.drop 0).take 12 = ["הפר", "האב", "ולא", "הפר", "הבעל", "הפר", "הבעל", "ולא", "הפר", "האב", "אינו", "מופר"] ∧
     (words.drop 27).take 4 = ["או", "אביה", "או", "בעלה"]) ∧
    (joint f b true ≠ (f || b) ↔ f ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

theorem ratification (b : Bool) :
    ((words.drop 51).take 5 = ["קיים", "אחד", "מהן", "למה", "לי"] ∧
     (words.drop 67).take 5 = ["וחזר", "המקיים", "ונשאל", "על", "הקמתו"]) ∧
    (joint true b false = false ∧ (joint true b true ≠ joint true b false ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem scope (m p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context67bp1.drop 0).take 4 = ["ולאו", "ממילא", "שמעת", "מינה"] ∧
     (words.drop 92).take 4 = ["ואם", "בית", "אישה", "נדרה"] ∧
     (words.drop 106).take 5 = ["למימר", "שאין", "הבעל", "מיפר", "בקודמין"]) ∧
    (husbandAlone m p ≠ m ↔ m = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.TwoPartnersInAnnulment
