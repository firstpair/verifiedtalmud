import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 43b:13–14. None or one. Rabbi Dosa and Rabbi Ḥanina ben Antigonus give other definitions. The word itself covers many eyebrows, and the words or a gibben add none or one. Rava says this is the exposition the Mishnah relies on. -/
namespace Talmud.EyebrowsOfTheGibben
open Catalog

def paragraph13 : List String := ["מתני׳", "אין", "לו", "גבינין", "או", "אין", "לו", "אלא", "גבין", "אחד", "זהו", "גבן", "האמור", "בתורה", "רבי", "דוסא", "אומר", "שגבינין", "שוכבין", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "שיש", "לו", "שני", "גבין", "ושתי", "שדראות:"]
def paragraph14 : List String := ["גמ׳", "וגבן", "דאין", "לו", "משמע", "ורמינהו", "גבן", "שיש", "לו", "גבינין", "הרבה", "אין", "לו", "גבינין", "או", "אין", "לו", "אלא", "גבין", "אחד", "מנין", "ת\"ל", "או", "גבן", "אמר", "רבא", "זהו", "מדרש", "או", "גבן:"]

def words : List String := paragraph13 ++ paragraph14
abbrev mishnahGibben (brows : Nat) : Bool := decide (brows ≤ 1)
abbrev baraitaGibben (brows : Nat) : Bool := brows != 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 14).take 5 = ["רבי", "דוסא", "אומר", "שגבינין", "שוכבין"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 19).take 4 = ["רבי", "חנינא", "בן", "אנטיגנוס"]) else
  if p = «rava» then decide ((words.drop 54).take 4 = ["אמר", "רבא", "זהו", "מדרש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 9 = ["אין", "לו", "גבינין", "או", "אין", "לו", "אלא", "גבין", "אחד"]) ∧
    (mishnahGibben 0 = true ∧ mishnahGibben 1 = true ∧ mishnahGibben 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 5 = ["גבן", "שיש", "לו", "גבינין", "הרבה"]) ∧
    (baraitaGibben 0 = true ∧ baraitaGibben 1 = true ∧ baraitaGibben 3 = true ∧ baraitaGibben 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EyebrowsOfTheGibben
