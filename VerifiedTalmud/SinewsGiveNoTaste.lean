import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 99b:8–9. The flag records the view that sinews impart flavor. Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka denies it. The man reported a permission to Rabbi Yehuda bar Zevina. -/
namespace Talmud.SinewsGiveNoTaste
open Catalog

def paragraph8 : List String := ["כיצד", "משערינן:", "אמר", "רב", "הונא", "כבשר", "בראשי", "לפתות", "מתני'", "דלא", "כהאי", "תנא", "דתניא", "רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "אין", "בגידין", "בנותן", "טעם"]
def paragraph9 : List String := ["ההוא", "דאתא", "לקמיה", "דרבי", "חנינא", "הוה", "יתיב", "רבי", "יהודה", "בר", "זבינא", "אבבא", "כי", "נפק", "אמר", "ליה", "מאי", "אמר", "לך", "אמר", "ליה", "שריא", "ניהליה"]

def words : List String := paragraph8 ++ paragraph9
abbrev forbids (sinewsFlavor : Bool) := sinewsFlavor

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 4).take 1 = ["הונא"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 14).take 7 = ["ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 29).take 2 = ["דרבי", "חנינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((paragraph8.drop 17).take 4 = ["רבי", "יוחנן", "בן", "ברוקה"]) else
  if p = «rabbi-yehudah-b-zevina» then decide ((paragraph9.drop 7).take 4 = ["רבי", "יהודה", "בר", "זבינא"]) else
  false

theorem textualCase (f : Bool) :
    (participant «rabbi-yohanan-b-berokah» = true ∧
     participant «rabbi-yehudah-b-zevina» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 22).take 4 = ["אין", "בגידין", "בנותן", "טעם"]) ∧
    (forbids f = false ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (participant «rabbi-yohanan-b-berokah» = true ∧
     participant «rabbi-yehudah-b-zevina» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 42).take 7 = ["מאי", "אמר", "לך", "אמר", "ליה", "שריא", "ניהליה"]) ∧
    (forbids a ≠ forbids b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SinewsGiveNoTaste
