import VerifiedTalmud.Catalog
/-! 94b:6. The flags mark a wicked man and a blessed house. Pekah son of Remaliah, who has no catalog entry, ate forty seahs of fledglings as dessert. Rabbi Yoḥanan names Hezekiah king of Judah, who was satisfied with a litra of greens. -/
namespace Talmud.CurseAndBlessingAtTheTable
open Catalog

def words : List String := ["א\"ר", "יוחנן", "מאי", "דכתיב", "(משלי", "ג,", "לג)", "מארת", "ה'", "בבית", "רשע", "ונוה", "צדיקים", "יבורך", "מארת", "ה'", "בבית", "רשע", "זה", "פקח", "בן", "רמליהו", "שהיה", "אוכל", "מ'", "סאה", "גוזלות", "בקינוח", "סעודה", "ונוה", "צדיקים", "יבורך", "זה", "חזקיה", "מלך", "יהודה", "שהיה", "אוכל", "ליטרא", "ירק", "בסעודה"]

abbrev dessertSeahs (wicked blessedHouse : Bool) : Nat := if wicked && !blessedHouse then 40 else 0
abbrev blessed (p : Person) : Bool := decide (p = «hezekiah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «hezekiah» then decide ((words.drop 33).take 1 = ["חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 22).take 5 = ["שהיה", "אוכל", "מ'", "סאה", "גוזלות"]) ∧
    (dessertSeahs true false = 40 ∧ dessertSeahs false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 32).take 4 = ["זה", "חזקיה", "מלך", "יהודה"]) ∧
    (blessed «hezekiah» = true ∧ ∀ p : Person, blessed p = true → p = «hezekiah») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.CurseAndBlessingAtTheTable
