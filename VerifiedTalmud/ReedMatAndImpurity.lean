import VerifiedTalmud.Catalog
/-! 20a:2–3. Abaye’s objection turns on the order of the words; only the equal treatment of the two sizes is modeled. The first tanna allows a large mat; Rabbi Eliezer is stricter and asks whether it can become impure. He is taken as Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.ReedMatAndImpurity
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "אביי", "אי", "הכי", "ר'", "אליעזר", "אומר", "אחת", "קטנה", "ואחת", "גדולה", "אחת", "גדולה", "ואחת", "קטנה", "מיבעי", "ליה"]
def paragraph3 : List String := ["ועוד", "כי", "פליגי", "בגדולה", "הוא", "דפליגי", "ורבי", "אליעזר", "לחומרא", "דתניא", "מחצלת", "הקנים", "בגדולה", "מסככין", "בה", "ר'", "אליעזר", "אומר", "אם", "אינה", "מקבלת", "טומאה", "מסככין", "בה"]

def words : List String := paragraph2 ++ paragraph3
abbrev sameRule (smallFit largeFit : Bool) := smallFit == largeFit
abbrev mayRoof (large susceptible eliezerView : Bool) := if eliezerView then !susceptible else large

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 1 = ["אליעזר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 4 = ["אחת", "קטנה", "ואחת", "גדולה"]) ∧
    (sameRule a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 6 = ["אם", "אינה", "מקבלת", "טומאה", "מסככין", "בה"]) ∧
    (mayRoof true s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReedMatAndImpurity
