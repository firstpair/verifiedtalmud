import VerifiedTalmud.Catalog
/-! 9a:16–17. A group of animals is called behema, as in “and many animals”. The flag marks Rabbi Shimon’s view (written ר"ש in the baraita, the project convention for shimon-bar-yochai), the number how many animals are substituted for one. Just as “it” is a single animal, so the substitute is single: two for one are not valid on his view. -/
namespace Talmud.OneAnimalForMany
open Catalog

def paragraph16 : List String := ["אמר", "לו", "מצינו", "בהמות", "שקרויה", "בהמה", "שנאמר", "(יונה", "ד,", "יא)", "ובהמה", "רבה", "ור\"ש", "בהמה", "רבה", "איקרי", "בהמה", "סתם", "לא", "איקרי"]
def paragraph17 : List String := ["וטעמא", "דר\"ש", "משום", "בהמה", "הוא", "והא", "טעמא", "דר\"ש", "משום", "הוא", "מה", "הוא", "מיוחד", "אף", "תמורה", "מיוחדת"]

def words : List String := paragraph16 ++ paragraph17
abbrev validCount (shimon : Bool) (n : Nat) : Bool := if shimon then decide (n = 1) else decide (1 ≤ n)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 3 = ["ור\"ש", "בהמה", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 2 = ["ובהמה", "רבה"]) ∧
    (validCount false 2 = true ∧ validCount false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 6 = ["מה", "הוא", "מיוחד", "אף", "תמורה", "מיוחדת"]) ∧
    (validCount true 2 = false ∧ validCount true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneAnimalForMany
