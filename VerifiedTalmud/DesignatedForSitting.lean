import VerifiedTalmud.Catalog
/-! 59a:3. The flag says whether for sitting. Excluded. -/
namespace Talmud.DesignatedForSitting
open Catalog

def words : List String := ["ור'", "יוחנן", "לא", "בעי", "מעין", "מלאכה", "ראשונה", "והתניא", "(ויקרא", "טו,", "כב)", "וכל", "כלי", "אשר", "ישב", "עליו", "וגו'", "יכול", "כפה", "סאה", "וישב", "עליה", "כפה", "תרקב", "וישב", "עליה", "יהא", "טמא", "תלמוד", "לומר", "אשר", "ישב", "עליו", "הזב", "מי", "שמיוחד", "לישיבה", "יצא", "זה", "שאומרים", "לו", "עמוד", "ונעשה", "מלאכתנו"]

abbrev impure5082 (forSitting : Bool) : Bool := forSitting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 3 = ["מי", "שמיוחד", "לישיבה"]) ∧
    (impure5082 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 7 = ["יצא", "זה", "שאומרים", "לו", "עמוד", "ונעשה", "מלאכתנו"]) ∧
    (impure5082 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DesignatedForSitting
