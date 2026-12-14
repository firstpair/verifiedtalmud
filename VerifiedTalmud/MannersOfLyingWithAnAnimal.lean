import VerifiedTalmud.Catalog
/-! 55a:2–3. Two for the woman, one for the man. The partner for whom intercourse is typical is liable in one manner only; the atypical partner on each orifice, counted as two. -/
namespace Talmud.MannersOfLyingWithAnAnimal
open Catalog

def paragraph2 : List String := ["דרש", "רב", "נחמן", "בר", "רב", "חסדא", "באשה", "שני", "משכבות", "ובבהמה", "משכב", "אחד"]
def paragraph3 : List String := ["מתקיף", "לה", "רב", "פפא", "אדרבה", "אשה", "דאורחה", "היא", "אמשכב", "מיחייב", "אמידעם", "אחרינא", "לא", "מחייב", "בהמה", "דלאו", "אורחא", "היא", "לחייב", "עלה", "על", "כל", "נקב", "ונקב"]

def words : List String := paragraph2 ++ paragraph3
abbrev mannersPappa (typicalPartner : Bool) : Nat := if typicalPartner then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-hisda» then decide ((words.drop 1).take 5 = ["רב", "נחמן", "בר", "רב", "חסדא"]) else
  if p = «rav-pappa» then decide ((words.drop 14).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (woman beast : Nat) :
    (inPassage «rav-nahman-b-hisda» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 6).take 6 = ["באשה", "שני", "משכבות", "ובבהמה", "משכב", "אחד"]) ∧
    (woman = 2 → beast = 1 → woman = beast + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-nahman-b-hisda» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 16).take 6 = ["אדרבה", "אשה", "דאורחה", "היא", "אמשכב", "מיחייב"]) ∧
    (mannersPappa true = 1 ∧ mannersPappa false = 2 ∧ mannersPappa true + 1 = mannersPappa false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MannersOfLyingWithAnAnimal
