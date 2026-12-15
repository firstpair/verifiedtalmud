import VerifiedTalmud.Catalog
/-! 159a:10–11. It is a King’s edict, not a suspicion of lying: otherwise Moses and Aaron would be unfit to testify for their father-in-law because they are not credible. The flags mark a relative and a liar; only the first matters. “In place of your fathers shall be your sons” is written as a blessing, not as law. The flags mark a claim through the grandfather and the verse as law. -/
namespace Talmud.KingsEdictOnTheSonInLaw
open Catalog

def paragraph10 : List String := ["ומאי", "קושיא", "דלמא", "גזירת", "מלך", "היא", "דאיהו", "לא", "מהימן", "ואחריני", "מהימני", "ולאו", "משום", "דמשקר", "דאי", "לא", "תימא", "הכי", "משה", "ואהרן", "לחותנם", "משום", "דלא", "מהימני", "הוא", "אלא", "גזירת", "מלך", "הוא", "שלא", "יעידו", "להם", "ה\"נ", "גזירת", "מלך", "הוא", "שלא", "יעיד", "על", "כתב", "ידו", "לחותנו"]
def paragraph11 : List String := ["אלא", "לעולם", "כדאמרינן", "מעיקרא", "ודקא", "קשיא", "לך", "תחת", "אבותיך", "יהיו", "בניך", "ההוא", "בברכה", "כתיב"]

def words : List String := paragraph10 ++ paragraph11
abbrev disqualified (relative liar : Bool) : Bool := relative
abbrev repossesses (viaGrandfather verseIsLaw : Bool) : Bool := viaGrandfather && verseIsLaw

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 18).take 1 = ["משה"]) else
  if p = «aaron» then decide ((words.drop 19).take 1 = ["ואהרן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 3).take 3 = ["גזירת", "מלך", "היא"]) ∧
    (disqualified true false = true ∧ disqualified false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (v : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 53).take 3 = ["ההוא", "בברכה", "כתיב"]) ∧
    (repossesses true false = false ∧ repossesses true true = true ∧ repossesses false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.KingsEdictOnTheSonInLaw
