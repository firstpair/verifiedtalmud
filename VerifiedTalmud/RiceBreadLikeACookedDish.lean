import VerifiedTalmud.Catalog
/-! 37a:2–3. The flags mark that it is treated like a cooked dish and that it is rice or millet bread. Then one recites a blessing before and after, as over a cooked dish. Code 0 is “who creates various kinds of nourishment”, 1 is “by whose word all things came to be”. A dish of the five species opens with the first; rice opens with the second. -/
namespace Talmud.RiceBreadLikeACookedDish
open Catalog

def paragraph2 : List String := ["ואורז", "[ודוחן]", "לא", "מברכינן", "בורא", "מיני", "מזונות", "והתניא", "הביאו", "לפניו", "פת", "אורז", "ופת", "דוחן", "מברך", "עליו", "תחלה", "וסוף", "כמעשה", "קדרה", "וגבי", "מעשה", "קדרה", "תניא", "בתחלה", "מברך", "עליו", "בורא", "מ\"מ", "ולבסוף", "מברך", "עליו", "ברכה", "אחת", "מעין", "שלש"]
def paragraph3 : List String := ["כמעשה", "קדרה", "ולא", "כמעשה", "קדרה", "כמעשה", "קדרה", "דמברכין", "עליו", "תחלה", "וסוף", "ולא", "כמעשה", "קדרה", "דאילו", "במעשה", "קדרה", "בתחלה", "בורא", "מיני", "מזונות", "ולבסוף", "ברכה", "אחת", "מעין", "ג'", "ואילו", "הכא", "בתחלה", "מברך", "עליו", "שהכל", "נהיה", "בדברו", "ולבסוף", "בורא", "נפשות", "רבות", "וחסרונן", "על", "כל", "מה", "שברא"]

def words : List String := paragraph2 ++ paragraph3
abbrev blessingsBeforeAndAfter (cookedLike riceBread : Bool) : Bool := cookedLike && riceBread
abbrev firstBlessing (fiveSpecies : Bool) : Nat := if fiveSpecies then 0 else 1

theorem textualCase (c r : Bool) :
    ((words.drop 8).take 12 = ["הביאו", "לפניו", "פת", "אורז", "ופת", "דוחן", "מברך", "עליו", "תחלה", "וסוף", "כמעשה", "קדרה"]) ∧
    (blessingsBeforeAndAfter c r = true ↔ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence  :
    ((words.drop 38).take 3 = ["ולא", "כמעשה", "קדרה"]) ∧
    (firstBlessing true = 0 ∧ firstBlessing false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RiceBreadLikeACookedDish
