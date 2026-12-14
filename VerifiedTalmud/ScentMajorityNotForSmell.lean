import VerifiedTalmud.Catalog
/-! 53a:32–33. Split the incense into amounts for sorcery, for perfuming garments and for smelling. The first two are each called a minority, and together they are assumed to exceed the third. A true flag means the scent is presumed to be made for smelling. In Tiberias and Tzippori at the named times it is presumed to be for garments. -/
namespace Talmud.ScentMajorityNotForSmell
open Catalog

def paragraph32 : List String := ["אטו", "כולהו", "לכשפים", "מקטרן", "ה\"ל", "מיעוטא", "לכשפים", "ומיעוטא", "נמי", "לגמר", "את", "הכלים", "אשתכח", "רובא", "דלאו", "לריחא", "עביד", "וכל", "רובא", "דלאו", "לריחא", "עביד", "לא", "מברך"]
def paragraph33 : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "המהלך", "בערבי", "שבתות", "בטבריא", "ובמוצאי", "שבתות", "בצפורי", "והריח", "ריח", "אינו", "מברך", "מפני", "שחזקתו", "אינו", "עשוי", "אלא", "לגמר", "בו", "את", "הכלים"]

def words : List String := paragraph32 ++ paragraph33
abbrev blesses (forScent : Bool) := forScent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 26).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוחנן"]) else
  false

theorem textualCase (w v s t : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["אשתכח", "רובא", "דלאו", "לריחא", "עביד"]) ∧
    (w + v + s = t → s < w + v → 2*s < t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 4 = ["והריח", "ריח", "אינו", "מברך"]) ∧
    (blesses f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ScentMajorityNotForSmell
