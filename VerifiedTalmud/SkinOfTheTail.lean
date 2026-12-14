import VerifiedTalmud.Catalog
/-! 28a:8–9. Amoraim: 0 Shmuel, 1 Rav Huna, 2 Rav Ḥisda. Shmuel and Rav Ḥisda do not follow Rav Huna, since they hold that the skin of the tail is like the tail. The equation of tail skin with the tail is already taught in Ḥullin; two of the three amoraim hold it. -/
namespace Talmud.SkinOfTheTail
open Catalog

def paragraph8 : List String := ["כולהו", "כשמואל", "לא", "אמרי", "רישא", "ר\"א", "וסיפא", "רבנן", "לא", "מוקמי", "כרב", "הונא", "לא", "אמרי", "עור", "אליה", "כאליה", "דמי", "קא", "משמע", "להו"]
def paragraph9 : List String := ["כרב", "חסדא", "מאי", "טעמא", "לא", "אמרי", "מאי", "קמ\"ל", "עור", "אליה", "כאליה", "דמי", "תנינא", "ואלו", "שעורותיהן", "כבשרן", "עור", "שתחת", "האליה"]

def words : List String := paragraph8 ++ paragraph9
abbrev skinLikeTail (amora : Nat) : Bool := amora != 1
abbrev holders : Nat := ((List.range 3).filter (fun w => skinLikeTail w)).length

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["כשמואל"]) else
  if p = «rav-huna» then decide ((words.drop 10).take 2 = ["כרב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 2 = ["כרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 12).take 6 = ["לא", "אמרי", "עור", "אליה", "כאליה", "דמי"]) ∧
    (skinLikeTail 0 = true ∧ skinLikeTail 2 = true ∧ skinLikeTail 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 34).take 6 = ["ואלו", "שעורותיהן", "כבשרן", "עור", "שתחת", "האליה"]) ∧
    (holders = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkinOfTheTail
