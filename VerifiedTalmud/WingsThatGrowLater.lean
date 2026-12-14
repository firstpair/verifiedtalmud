import VerifiedTalmud.Catalog
/-! 65a:8–9. The first flag marks wings it has now, the second wings that will grow later. A creature such as the zaḥal, which Abaye identifies, is permitted because they grow later. Each repetition adds one kind: the vineyard bird, the Jerusalem yoḥana, the artzuviya and the razbanit. -/
namespace Talmud.WingsThatGrowLater
open Catalog

def paragraph8 : List String := ["ת\"ר", "אין", "לו", "עכשיו", "ועתיד", "לגדל", "לאחר", "זמן", "כגון", "הזחל", "מותר", "ר\"א", "בר'", "יוסי", "אומר", "(ויקרא", "יא,", "כא)", "אשר", "לא", "כרעים", "אף", "על", "פי", "שאין", "לו", "עכשיו", "ועתיד", "לגדל", "לאחר", "זמן", "מאי", "זחל", "אמר", "אביי", "אסקרין"]
def paragraph9 : List String := ["ת\"ר", "(ויקרא", "יא,", "כב)", "את", "אלה", "מהם", "תאכלו", "את", "הארבה", "וגו'", "ארבה", "זה", "גובאי", "סלעם", "זה", "רשון", "חרגול", "זה", "ניפול", "חגב", "זה", "גדיאן", "מה", "ת\"ל", "(ויקרא", "יא,", "טו)", "למינו", "למינהו", "למינהו", "למינהו", "ד'", "פעמים", "להביא", "ציפורת", "כרמים", "ויוחנא", "ירושלמית", "והערצוביא", "והרזבנית"]

def words : List String := paragraph8 ++ paragraph9
abbrev permittedLocust (wingsNow growsLater : Bool) := wingsNow || growsLater
abbrev namedKinds : Nat := 4
abbrev addedKinds : Nat := 4

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 33).take 3 = ["אמר", "אביי", "אסקרין"]) else
  false

theorem textualCase (n g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 10 = ["אין", "לו", "עכשיו", "ועתיד", "לגדל", "לאחר", "זמן", "כגון", "הזחל", "מותר"]) ∧
    (permittedLocust false true = true ∧ (permittedLocust n g = false ↔ (n = false ∧ g = false))) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases g <;> decide

theorem consequence (k : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 70).take 7 = ["להביא", "ציפורת", "כרמים", "ויוחנא", "ירושלמית", "והערצוביא", "והרזבנית"]) ∧
    (k = namedKinds + addedKinds → k = 8) := by
  refine ⟨by decide, ?_⟩
  unfold namedKinds addedKinds
  omega

end Talmud.WingsThatGrowLater
