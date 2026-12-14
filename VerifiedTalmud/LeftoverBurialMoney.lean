import VerifiedTalmud.Catalog
/-! 48a:20–21. The first flag marks that the dead man forgoes the disgrace of a cheaper burial for his heirs, the second that designation of money would matter. For Rava, designation is of no account, and the first tanna holds that he forgoes it in favour of his heirs. The first flag marks certainty that the dead man did not forgo his honour, the second doubt about it. Rabbi Meir is in doubt, so the money is left until Elijah comes; Rabbi Natan is certain he did not forgo it, so a monument is built on his grave. Rabbi Natan is the Tanna Rabbi Natan; ר"מ is Rabbi Meir. -/
namespace Talmud.LeftoverBurialMoney
open Catalog

def paragraph20 : List String := ["ורבא", "מתרץ", "לטעמיה", "לכ\"ע", "הזמנה", "לאו", "מילתא", "היא", "תנא", "קמא", "סבר", "כי", "בזו", "ליה", "אחולי", "מחיל", "זילותיה", "גבי", "יורשין"]
def paragraph21 : List String := ["ור\"מ", "מספקא", "ליה", "אי", "מחיל", "אי", "לא", "מחיל", "הלכך", "לא", "יגע", "בהן", "כו'", "ורבי", "נתן", "פשיטא", "ליה", "דלא", "מחיל", "הלכך", "יעשה", "דימוס", "על", "קברו", "או", "זילוף", "לפני", "מטתו"]

def words : List String := paragraph20 ++ paragraph21
abbrev heirsTake (forgoes designatedMatters : Bool) := forgoes && !designatedMatters
abbrev monument (certainNotForgone doubt : Bool) := certainNotForgone && !doubt

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ורבא", "מתרץ"]) else
  if p = «rabbi-meir» then decide ((words.drop 19).take 1 = ["ור\"מ"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 32).take 2 = ["ורבי", "נתן"]) else
  false

theorem textualCase (d f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 8).take 11 = ["תנא", "קמא", "סבר", "כי", "בזו", "ליה", "אחולי", "מחיל", "זילותיה", "גבי", "יורשין"]) ∧
    (heirsTake true false = true ∧ heirsTake false d = false ∧ heirsTake f true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (d c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 32).take 6 = ["ורבי", "נתן", "פשיטא", "ליה", "דלא", "מחיל"]) ∧
    (monument true false = true ∧ monument false d = false ∧ monument c true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.LeftoverBurialMoney
