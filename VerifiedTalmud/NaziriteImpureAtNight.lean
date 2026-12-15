import VerifiedTalmud.Catalog
/-! 9a:15–17. The flags mark impurity during the day and Rabbi Yoḥanan’s view. Ḥizkiya says one impure by day brings a second set of offerings and one impure in the preceding night does not. Rabbi Yoḥanan says that even if he became impure in the night he brings them, so on his view the time of impurity does not matter; Rabbi Yirmeya then distinguishes impurity, which has redress. -/
namespace Talmud.NaziriteImpureAtNight
open Catalog

def paragraph15 : List String := ["והאמר", "חזקיה", "נטמא", "ביום", "מביא", "בלילה", "אינו", "מביא"]
def paragraph16 : List String := ["ורבי", "יוחנן", "אמר", "אף", "בלילה", "נמי", "מביא"]
def paragraph17 : List String := ["א\"ר", "ירמיה", "שאני", "טומאה", "דיש", "לה", "תשלומין", "בפסח", "שני"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev bringsSecondSet (impureByDay rYohanansView : Bool) : Bool := impureByDay || rYohanansView

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 2 = ["והאמר", "חזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 15).take 2 = ["א\"ר", "ירמיה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 2).take 6 = ["נטמא", "ביום", "מביא", "בלילה", "אינו", "מביא"]) ∧
    (bringsSecondSet true v = true ∧ bringsSecondSet false false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (d : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 11).take 4 = ["אף", "בלילה", "נמי", "מביא"]) ∧
    (bringsSecondSet d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NaziriteImpureAtNight
