import VerifiedTalmud.Catalog
/-! 17a:17. Rabbi Ḥanina (bar Ḥama) and Rabbi Yonatan (the Amora) reach two paths; flags: the path passes the idolatry door, that inclination was nullified. The door of idolatry, whose inclination had been nullified, not the brothel’s. -/
namespace Talmud.TwoPathsPastIdolatryAndHarlotry
open Catalog

def words : List String := ["ר'", "חנינא", "ור'", "יונתן", "הוו", "קאזלי", "באורחא", "מטו", "להנהו", "תרי", "שבילי", "חד", "פצי", "אפיתחא", "דעבודת", "כוכבים", "וחד", "פצי", "אפיתחא", "דבי", "זונות", "אמר", "ליה", "חד", "לחבריה", "ניזיל", "אפיתחא", "דעבודת", "כוכבים"]

abbrev chooses (idolatryDoor inclinationNullified : Bool) : Bool := idolatryDoor && inclinationNullified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 1 = ["חנינא"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 3).take 1 = ["יונתן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 11).take 10 = ["חד", "פצי", "אפיתחא", "דעבודת", "כוכבים", "וחד", "פצי", "אפיתחא", "דבי", "זונות"]) ∧
    (chooses a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 25).take 4 = ["ניזיל", "אפיתחא", "דעבודת", "כוכבים"]) ∧
    (chooses true true = true ∧ chooses false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPathsPastIdolatryAndHarlotry
