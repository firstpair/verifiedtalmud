import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 93b:14–15. Ten in every hundred figs, as with ten soured jars in a hundred. The model counts the allowance. The flags mark legumes and dirt in the grain. The buyer accepts a quarter-kav of legumes per se’a, not of dirt; the Gemara challenges this from Rabba bar Ḥiyya Ketosfa’a in Rabba’s name. Plain Rabba is taken to be Rabba bar Naḥmani. -/
namespace Talmud.TenWormyFigsPerHundred
open Catalog

def paragraph14 : List String := ["מתני׳", "המוכר", "פירות", "לחבירו", "הרי", "זה", "מקבל", "עליו", "רובע", "טנופת", "לסאה", "תאנים", "מקבל", "עליו", "עשר", "מתולעות", "למאה", "מרתף", "של", "יין", "מקבל", "עליו", "עשר", "קוססות", "למאה", "קנקנים", "בשרון", "מקבל", "עליו", "עשר", "פיטסות", "למאה:"]
def paragraph15 : List String := ["גמ׳", "תאני", "רב", "קטינא", "רובע", "קטנית", "לסאה", "ועפרורית", "לא", "והאמר", "רבה", "בר", "חייא", "קטוספאה", "משמיה", "דרבה", "בורר", "צרור", "מגרנו", "של", "חברו"]

def words : List String := paragraph14 ++ paragraph15
abbrev wormyAllowed (hundreds : Nat) : Nat := 10 * hundreds
abbrev quarterAccepted (legumes dirt : Bool) := legumes && !dirt

def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((words.drop 34).take 2 = ["רב", "קטינא"]) else
  if p = «rabba-b-hiyya-ketosfaa» then decide ((words.drop 42).take 4 = ["רבה", "בר", "חייא", "קטוספאה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 47).take 1 = ["דרבה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-ketina» = true ∧
     inPassage «rabba-b-hiyya-ketosfaa» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 5 = ["מקבל", "עליו", "עשר", "מתולעות", "למאה"]) ∧
    (wormyAllowed 1 = 10 ∧ wormyAllowed (n + 1) = wormyAllowed n + 10) := by
  refine ⟨by decide, ?_⟩
  unfold wormyAllowed
  omega

theorem consequence (l : Bool) :
    (inPassage «rav-ketina» = true ∧
     inPassage «rabba-b-hiyya-ketosfaa» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 36).take 5 = ["רובע", "קטנית", "לסאה", "ועפרורית", "לא"]) ∧
    (quarterAccepted true false = true ∧ quarterAccepted l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TenWormyFigsPerHundred
