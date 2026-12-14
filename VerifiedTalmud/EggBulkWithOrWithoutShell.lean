import VerifiedTalmud.Catalog
/-! 83a:3. The flag marks including the shell; the numbers are the volumes of the egg and of its shell. Rabbi Natan and Rabbi Dosa include the shell. Rabbi Natan is taken as Rabbi Natan the Babylonian; Rabbi Dosa is left unnamed, since the catalog has more than one. The Rabbis measure the egg without its shell, which is never larger than the measure with the shell. -/
namespace Talmud.EggBulkWithOrWithoutShell
open Catalog

def words : List String := ["ואילו", "גבי", "טומאת", "אוכלין", "תניא", "רבי", "נתן", "ורבי", "דוסא", "אמרו", "כביצה", "שאמרו", "כמוה", "וכקליפתה", "וחכ\"א", "כמוה", "בלא", "קליפתה"]

abbrev eggBulk (withShell : Bool) (egg shell : Nat) : Nat := egg + (if withShell then shell else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 5).take 2 = ["רבי", "נתן"]) else
  false

theorem textualCase (e s : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 12).take 2 = ["כמוה", "וכקליפתה"]) ∧
    (eggBulk true e s = e + s) := by
  refine ⟨by decide, ?_⟩
  simp [eggBulk]

theorem consequence (e s : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 15).take 3 = ["כמוה", "בלא", "קליפתה"]) ∧
    (eggBulk false e s = e ∧ eggBulk false e s ≤ eggBulk true e s) := by
  refine ⟨by decide, ?_⟩
  simp [eggBulk]

end Talmud.EggBulkWithOrWithoutShell
