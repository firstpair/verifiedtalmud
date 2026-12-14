import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 70a:10. The flags mark marrying a woman unsuited by lineage and bringing a flaw on the family. Either earns the binding and the lashes. The alternative attribution to Rabbi Salla and the source Rav Hamnuna are not linked: the catalog’s Rav Salla is spelled רב, and Rav Hamnuna has several entries. Count one who disqualifies his offspring, one who flaws his family, and one who marries an unsuited woman. -/
namespace Talmud.WoeToWhoMarriesUnfit
open Catalog

def words : List String := ["ואמר", "רבה", "בר", "רב", "אדא", "ואמרי", "לה", "אמר", "רבי", "סלא", "אמר", "רב", "המנונא", "כל", "הנושא", "אשה", "שאינה", "הוגנת", "לו", "אליהו", "כופתו", "והקב\"ה", "רוצעו", "ותנא", "על", "כולם", "אליהו", "כותב", "והקב\"ה", "חותם", "אוי", "לו", "לפוסל", "את", "זרעו", "ולפוגם", "את", "משפחתו", "ולנושא", "אשה", "שאינה", "הוגנת", "לו", "אליהו", "כופתו", "והקב\"ה", "רוצעו"]

abbrev punished (marriesUnfit flawsFamily : Bool) : Bool := marriesUnfit || flawsFamily
abbrev woes (offspring family wife : Nat) : Nat := offspring + family + wife

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-adda» then decide ((words.drop 1).take 4 = ["רבה", "בר", "רב", "אדא"]) else
  if p = «elijah» then decide ((words.drop 19).take 2 = ["אליהו", "כופתו"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rabbah-b-rav-adda» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 13).take 8 = ["כל", "הנושא", "אשה", "שאינה", "הוגנת", "לו", "אליהו", "כופתו"]) ∧
    (punished m f = true ↔ m = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbah-b-rav-adda» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 32).take 8 = ["לפוסל", "את", "זרעו", "ולפוגם", "את", "משפחתו", "ולנושא", "אשה"]) ∧
    (a = 1 → b = 1 → c = 1 → woes a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold woes
  omega

end Talmud.WoeToWhoMarriesUnfit
