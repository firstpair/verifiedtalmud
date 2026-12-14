import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:23–24. The first flag marks “True and Firm” said in the morning, the second “True and Trustworthy” at night; Rabba bar Ḥinena Sava in Rav’s name requires both. Code 1 is bowing, 2 standing upright: bow at “Blessed”, straighten at the Name. -/
namespace Talmud.TrueAndFirmAndBowing
open Catalog

def paragraph23 : List String := ["אמר", "רבה", "בר", "חיננא", "סבא", "משמיה", "דרב", "כל", "שלא", "אמר", "אמת", "ויציב", "שחרית", "ואמת", "ואמונה", "ערבית", "לא", "יצא", "ידי", "חובתו", "שנאמר", "(תהלים", "צב,", "ג)", "להגיד", "בבקר", "חסדך", "ואמונתך", "בלילות:"]
def paragraph24 : List String := ["ואמר", "רבה", "בר", "חיננא", "[סבא]", "משמיה", "דרב", "המתפלל", "כשהוא", "כורע", "כורע", "בברוך", "וכשהוא", "זוקף", "זוקף", "בשם"]

def words : List String := paragraph23 ++ paragraph24
abbrev fulfilled (morningTrueFirm eveningTrueFaithful : Bool) := morningTrueFirm && eveningTrueFaithful
abbrev posture (atBlessed atName : Bool) : Nat := if atBlessed then 1 else if atName then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabba-b-hinena-sava» then decide ((words.drop 1).take 4 = ["רבה", "בר", "חיננא", "סבא"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (m e : Bool) :
    (inPassage «rabba-b-hinena-sava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["כל", "שלא", "אמר", "אמת", "ויציב", "שחרית"]) ∧
    (fulfilled m e = true ↔ (m = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence  :
    (inPassage «rabba-b-hinena-sava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 6 = ["כורע", "בברוך", "וכשהוא", "זוקף", "זוקף", "בשם"]) ∧
    (posture true false = 1 ∧ posture false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrueAndFirmAndBowing
