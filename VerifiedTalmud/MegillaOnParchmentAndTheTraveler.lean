import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 19a:3–4. Esther’s writing is compared with Baruch’s, “upon the scroll with ink”: the first flag marks the scroll, the second ink; both are needed. The first flag marks that he will return home, the second that his home is walled, the third that the place he is in is walled. One who will return reads as at home; otherwise as the people where he is. -/
namespace Talmud.MegillaOnParchmentAndTheTraveler
open Catalog

def paragraph3 : List String := ["על", "הספר", "ובדיו", "וכו':", "מנלן", "אתיא", "כתיבה", "כתיבה", "כתיב", "הכא", "(אסתר", "ט,", "כט)", "ותכתב", "אסתר", "המלכה", "וכתיב", "התם", "(ירמיהו", "לו,", "יח)", "ויאמר", "להם", "ברוך", "מפיו", "יקרא", "אלי", "את", "כל", "הדברים", "האלה", "ואני", "כותב", "על", "הספר", "בדיו:"]
def paragraph4 : List String := ["מתני׳", "בן", "עיר", "שהלך", "לכרך", "ובן", "כרך", "שהלך", "לעיר", "אם", "עתיד", "לחזור", "למקומו", "קורא", "כמקומו", "ואם", "לאו", "קורא", "עמהן"]

def words : List String := paragraph3 ++ paragraph4
abbrev valid (onScroll withInk : Bool) : Bool := onScroll && withInk
abbrev readsOnFifteenth (willReturn homeWalled hereWalled : Bool) : Bool := if willReturn then homeWalled else hereWalled

def inPassage (p : Person) : Bool :=
  if p = «esther» then decide ((words.drop 14).take 1 = ["אסתר"]) else
  if p = «barukh-ben-neriah» then decide ((words.drop 23).take 1 = ["ברוך"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((paragraph3.drop 18).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (s i : Bool) :
    (participant «jeremiah» = true) ∧
    ((inPassage «esther» = true ∧
     inPassage «barukh-ben-neriah» = true ∧
     (words.drop 31).take 4 = ["ואני", "כותב", "על", "הספר"]) ∧
    (valid s i = true ↔ s = true ∧ i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (h w : Bool) :
    (participant «jeremiah» = true) ∧
    ((inPassage «esther» = true ∧
     inPassage «barukh-ben-neriah» = true ∧
     (words.drop 45).take 6 = ["אם", "עתיד", "לחזור", "למקומו", "קורא", "כמקומו"]) ∧
    ((readsOnFifteenth true h w = h) ∧ (readsOnFifteenth false h w = w))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

end Talmud.MegillaOnParchmentAndTheTraveler
