import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 52a:8–9. The first flag selects the view of Rabbi Akiva, who appears as an abbreviation; the second marks an idol of a Jew. On that view a gentile’s idol is forbidden once carved and a Jew’s once worshipped; the other view reverses the two. A gentile can revoke the status of his own god. The first flag marks a revocation by a gentile, the second an idol of a gentile. -/
namespace Talmud.CarvedImageOfTheGentile
open Catalog

def paragraph8 : List String := ["ור\"ע", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "דאסורה", "מיד", "מנא", "ליה", "אמר", "עולא", "אמר", "קרא", "(דברים", "ז,", "כה)", "פסילי", "אלהיהם", "תשרפון", "באש", "משפסלו", "נעשה", "אלוה"]
def paragraph9 : List String := ["ואידך", "ההוא", "מיבעי", "ליה", "לכדתני", "רב", "יוסף", "דתני", "רב", "יוסף", "מנין", "לעובד", "כוכבים", "שפוסל", "אלוהו", "שנאמר", "פסילי", "אלהיהם", "תשרפון", "באש"]

def words : List String := paragraph8 ++ paragraph9
abbrev forbiddenNow (akivaView ofJew worshipped : Bool) := worshipped || (akivaView != ofJew)
abbrev revoked (byGentile ofGentile : Bool) := byGentile && ofGentile

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 10).take 4 = ["אמר", "עולא", "אמר", "קרא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 28).take 3 = ["לכדתני", "רב", "יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((paragraph8.drop 0).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (w : Bool) :
    (participant «rabbi-akiva» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 21).take 3 = ["משפסלו", "נעשה", "אלוה"]) ∧
    (forbiddenNow true false w = true ∧ forbiddenNow true true w = w ∧ forbiddenNow false true w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (g : Bool) :
    (participant «rabbi-akiva» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 34).take 5 = ["מנין", "לעובד", "כוכבים", "שפוסל", "אלוהו"]) ∧
    (revoked true true = true ∧ revoked false g = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.CarvedImageOfTheGentile
