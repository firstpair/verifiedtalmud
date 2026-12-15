import VerifiedTalmud.Catalog
/-! 17a:14–16. The flags mark that the other clauses speak of those who slaughter and that this clause does. Rabba argues that the clauses are parallel, so all must have the same subject. The numbers count the cases added by each repetition of “all”: one adds a Cuthean and one adds an apostate Jew, two in all. -/
namespace Talmud.RavaOnAllSlaughterAndAnyInstrument
open Catalog

def paragraph14 : List String := ["אמר", "רבה", "שנית", "הכל", "שוחטין", "ולעולם", "שוחטין", "בכל", "שוחטים", "מאי", "משנית", "ליה"]
def paragraph15 : List String := ["וכי", "תימא", "בין", "בצור", "בין", "בזכוכית", "בין", "בקרומית", "של", "קנה", "הא", "דומיא", "דהנך", "קתני", "אי", "הנך", "בשוחטין", "האי", "נמי", "בשוחטין", "ואי", "הנך", "בנשחטין", "האי", "נמי", "בנשחטין"]
def paragraph16 : List String := ["אלא", "אמר", "רבא", "הכל", "שוחטין", "חדא", "לאתויי", "כותי", "וחדא", "לאתויי", "ישראל", "מומר", "לעולם", "שוחטין", "בין", "ביום", "בין", "בלילה", "בין", "בראש", "הגג", "בין", "בראש", "הספינה", "בכל", "שוחטין", "בין", "בצור", "בין", "בזכוכית", "בין", "בקרומית", "של", "קנה:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev sameSubject (othersAboutSlaughterers thisAboutSlaughterers : Bool) := othersAboutSlaughterers == thisAboutSlaughterers
abbrev includedSlaughterers (kuthi apostate : Nat) : Nat := kuthi + apostate

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rava» then decide ((words.drop 40).take 1 = ["רבא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 4 = ["הא", "דומיא", "דהנך", "קתני"]) ∧
    (sameSubject x x = true ∧ sameSubject true false = false ∧ sameSubject false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (c m : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 7 = ["חדא", "לאתויי", "כותי", "וחדא", "לאתויי", "ישראל", "מומר"]) ∧
    (c = 1 → m = 1 → includedSlaughterers c m = 2) := by
  refine ⟨by decide, ?_⟩
  unfold includedSlaughterers
  omega

end Talmud.RavaOnAllSlaughterAndAnyInstrument
