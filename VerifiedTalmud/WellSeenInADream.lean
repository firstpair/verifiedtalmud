import VerifiedTalmud.Catalog
/-! 56b:7. Code 1 is peace, code 2 Torah found, code 3 life itself. Rabbi Ḥanina (bar Ḥama, the Amora usually so named in the Bavli) reads peace from Isaac’s wells; the Tanna Rabbi Natan reads Torah. Rava takes the living water literally, as life, unlike Rabbi Ḥanina. -/
namespace Talmud.WellSeenInADream
open Catalog

def words : List String := ["אמר", "רבי", "חנינא", "הרואה", "באר", "בחלום", "רואה", "שלום", "שנאמר", "(בראשית", "כו,", "יט)", "ויחפרו", "עבדי", "יצחק", "בנחל", "וימצאו", "שם", "באר", "מים", "חיים", "ר'", "נתן", "אומר", "מצא", "תורה", "שנאמר", "(משלי", "ח,", "לה)", "כי", "מוצאי", "מצא", "חיים", "וכתיב", "הכא", "באר", "מים", "חיים", "רבא", "אמר", "חיים", "ממש"]

abbrev wellSign (p : Person) : Nat := if p = «rabbi-chanina-b-chama» then 1 else if p = «rabbi-natan-habavli» then 2 else if p = «rava» then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 2 = ["רבי", "חנינא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 21).take 2 = ["ר'", "נתן"]) else
  if p = «rava» then decide ((words.drop 39).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["הרואה", "באר", "בחלום", "רואה", "שלום"]) ∧
    (wellSign «rabbi-chanina-b-chama» = 1 ∧ wellSign «rabbi-natan-habavli» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 4 = ["רבא", "אמר", "חיים", "ממש"]) ∧
    (wellSign «rava» = 3 ∧ wellSign «rava» ≠ wellSign «rabbi-chanina-b-chama») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WellSeenInADream
