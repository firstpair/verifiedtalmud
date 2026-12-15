import VerifiedTalmud.Catalog
/-! 5b:18–22. Rabbi Yose son of Rabbi Ḥanina counts one mention each for cattle, sheep and goats: three in all. Each source has a distinction of its own (libations, fat tail, the individual’s offering for idolatry), so no case follows from any single other. -/
namespace Talmud.FirstbornPortionsForAllThree
open Catalog

def paragraph18 : List String := ["דאמר", "ר'", "יוסי", "בר'", "חנינא", "למה", "נאמרו", "אימורין", "בבכור", "שור", "אימורין", "בבכור", "כשב", "אימורין", "בבכור", "עז"]
def paragraph19 : List String := ["צריכא", "דאי", "כתב", "רחמנא", "בבכור", "שור", "שכן", "נתרבה", "בנסכים"]
def paragraph20 : List String := ["כשב", "שכן", "נתרבה", "באליה"]
def paragraph21 : List String := ["בעז", "שכן", "נתרבה", "אצל", "עבודת", "כוכבים", "ביחיד"]
def paragraph22 : List String := ["חדא", "מחדא", "לא", "אתיא", "תיתי", "חדא", "מתרתי"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
abbrev mentions (cattle sheep goats : Nat) : Nat := cattle + sheep + goats
abbrev derivable (sourceHasDistinction : Bool) (sources : Nat) : Bool := !sourceHasDistinction && decide (1 ≤ sources)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 4 = ["ר'", "יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 9 = ["אימורין", "בבכור", "שור", "אימורין", "בבכור", "כשב", "אימורין", "בבכור", "עז"]) ∧
    (g = 1 → mentions 1 1 g = 3) := by
  refine ⟨by decide, ?_⟩
  unfold mentions
  omega

theorem consequence (s : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 36).take 4 = ["חדא", "מחדא", "לא", "אתיא"]) ∧
    (derivable true s = false) := by
  refine ⟨by decide, ?_⟩
  simp [derivable]

end Talmud.FirstbornPortionsForAllThree
