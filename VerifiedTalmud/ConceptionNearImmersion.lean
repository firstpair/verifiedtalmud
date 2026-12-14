import VerifiedTalmud.Catalog
/-! 31b:3–4. The first flag marks intercourse and the second its nearness to the immersion that ends her menstrual impurity. The first source is the Aramaic rendering of the verse about purifying a house; the second, introduced by “if you wish, say,” is the verse “purge me with hyssop.” -/
namespace Talmud.ConceptionNearImmersion
open Catalog

def paragraph3 : List String := ["ורבי", "יוחנן", "אמר", "סמוך", "לטבילה", "שנאמר", "(תהלים", "נא,", "ז)", "ובחטא", "יחמתני", "אמי"]
def paragraph4 : List String := ["מאי", "משמע", "דהאי", "חטא", "לישנא", "דדכויי", "הוא", "דכתיב", "(ויקרא", "יד,", "מט)", "וחטא", "את", "הבית", "ומתרגמינן", "וידכי", "ית", "ביתא", "ואי", "בעית", "אימא", "מהכא", "(תהלים", "נא,", "ט)", "תחטאני", "באזוב", "ואטהר"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayConceive (intercourse nearImmersion : Bool) := intercourse && nearImmersion
abbrev sources (first alternative : Nat) : Nat := first + alternative

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (i n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["ורבי", "יוחנן", "אמר", "סמוך", "לטבילה"]) ∧
    (mayConceive i n = true → n = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 4 = ["ואי", "בעית", "אימא", "מהכא"]) ∧
    (a = 1 → b = 1 → sources a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold sources
  omega

end Talmud.ConceptionNearImmersion
