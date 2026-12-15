import VerifiedTalmud.Catalog
/-! 12a:6–7. Nehemiah 8:15 lists olive, wild olive, myrtle, palm and dense-leaved boughs: two of olive and three more, five kinds in all. The first flag marks wild myrtle, the second use for the sukka. Rav Ḥisda explains that wild myrtle serves for the sukka roofing and the dense-leaved bough, the true myrtle, for the lulav. -/
namespace Talmud.WildMyrtleForTheSukka
open Catalog

def paragraph6 : List String := ["רב", "חסדא", "אמר", "מהכא", "(נחמיה", "ח,", "טו)", "צאו", "ההר", "והביאו", "עלי", "זית", "ועלי", "עץ", "שמן", "ועלי", "הדס", "ועלי", "תמרים", "ועלי", "עץ", "עבות"]
def paragraph7 : List String := ["היינו", "הדס", "היינו", "עץ", "עבות", "אמר", "רב", "חסדא", "הדס", "שוטה", "לסוכה", "ועץ", "עבות", "ללולב:"]

def words : List String := paragraph6 ++ paragraph7
abbrev kinds (fruitTrees leafy : Nat) : Nat := fruitTrees + leafy
abbrev usedFor (wildMyrtle forSukka : Bool) : Bool := wildMyrtle == forSukka

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (l : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 5 = ["צאו", "ההר", "והביאו", "עלי", "זית"]) ∧
    (l = 3 → kinds 2 l = 5) := by
  refine ⟨by decide, ?_⟩
  unfold kinds
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 30).take 5 = ["הדס", "שוטה", "לסוכה", "ועץ", "עבות"]) ∧
    (usedFor true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WildMyrtleForTheSukka
