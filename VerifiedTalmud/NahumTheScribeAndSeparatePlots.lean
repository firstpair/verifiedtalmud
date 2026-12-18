import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 56b:12–13. In Naḥum the scribe’s teaching each planting location requires its own peah. With two sites accounted for, extending compliance to the three-site case requires exactly the contribution from the added site. Rav Naḥman bar Yitzḥak notes the omission of Joshua and Caleb. If one records a chain while suppressing those two names, a longer chain including them and a shorter one without them can have exactly the same recorded list. This does not decide the actual route of transmission. -/
namespace Talmud.NahumTheScribeAndSeparatePlots
open Catalog

def paragraph12 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אף", "אנן", "נמי", "תנינא", "אמר", "נחום", "הלבלר", "כך", "מקובלני", "מרבי", "מיאשא", "שקיבל", "מאבא", "שקבל", "מן", "הזוגות", "שקבלו", "מן", "הנביאים", "הלכה", "למשה", "מסיני", "בזורע", "שבת", "וחרדל", "בשנים", "ושלשה", "מקומות", "שנותן", "פאה", "מכל", "אחד", "ואחד"]
def paragraph13 : List String := ["ואילו", "יהושע", "וכלב", "לא", "קחשיב", "ש\"מ:"]

def words : List String := paragraph12 ++ paragraph13
def complete (n : Nat) (p : Nat → Bool) := ∀ i, i < n → p i = true

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «nahum-the-scribe» then decide ((words.drop 10).take 2 = ["נחום", "הלבלר"]) else
  if p = «moses» then decide ((words.drop 25).take 1 = ["למשה"]) else
  if p = «joshua» then decide ((words.drop 39).take 1 = ["יהושע"]) else
  if p = «caleb» then decide ((words.drop 40).take 1 = ["וכלב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «meyasha-of-peah» then decide ((paragraph12.drop 14).take 2 = ["מרבי", "מיאשא"]) else
  false

theorem textualCase (p : Nat → Bool) :
    (participant «meyasha-of-peah» = true) ∧
    ((inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «nahum-the-scribe» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     (words.drop 27).take 6 = ["בזורע", "שבת", "וחרדל", "בשנים", "ושלשה", "מקומות"] ∧
     (words.drop 33).take 5 = ["שנותן", "פאה", "מכל", "אחד", "ואחד"]) ∧
    (complete 3 p ↔ complete 2 p ∧ p 2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h 2 (by omega)⟩
  · rintro ⟨h,k⟩ i hi; by_cases e : i = 2
    · exact e.symm ▸ k
    · exact h i (by omega)

theorem consequence  :
    (participant «meyasha-of-peah» = true) ∧
    ((inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «nahum-the-scribe» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     (words.drop 21).take 6 = ["שקבלו", "מן", "הנביאים", "הלכה", "למשה", "מסיני"] ∧
     (words.drop 38).take 6 = ["ואילו", "יהושע", "וכלב", "לא", "קחשיב", "ש\"מ:"]) ∧
    (let keep := fun p : Person => decide (p ≠ «joshua» ∧ p ≠ «caleb»)
    [«nahum-the-scribe»,«moses»] ≠ [«nahum-the-scribe»,«joshua»,«caleb»,«moses»] ∧ [«nahum-the-scribe»,«joshua»,«caleb»,«moses»].filter keep = [«nahum-the-scribe»,«moses»].filter keep)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NahumTheScribeAndSeparatePlots
