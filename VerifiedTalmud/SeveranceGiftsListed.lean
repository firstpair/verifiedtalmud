import VerifiedTalmud.Catalog
/-! 16b:8–10. Six years, the Jubilee, the master’s death and a maidservant’s signs of puberty: one each makes four, and the father’s death is not among them. Rav Safra’s view on signs is cited in the reply. The first flag marks that signs of puberty change the body, the second that the father’s death changes it too; since signs do and the father’s death does not, the inference fails. -/
namespace Talmud.SeveranceGiftsListed
open Catalog

def paragraph8 : List String := ["מתיב", "רב", "עמרם", "ואלו", "מעניקים", "להם", "היוצא", "בשנים", "וביובל", "ובמיתת", "האדון", "ואמה", "העבריה", "בסימנים", "ואם", "איתא", "ניתני", "נמי", "מיתת", "אב", "וכי", "תימא", "תנא", "ושייר", "והא", "אלו", "קתני"]
def paragraph9 : List String := ["וכי", "תימא", "דבר", "שיש", "לו", "קצבה", "קתני", "דבר", "שאין", "לו", "קצבה", "לא", "קתני", "והא", "סימנין", "דאין", "להם", "קצבה", "וקתני", "וכי", "תימא", "ה\"נ", "כדרב", "ספרא", "האיכא", "מיתת", "אדון", "תיובתא", "דריש", "לקיש", "תיובתא"]
def paragraph10 : List String := ["והא", "ריש", "לקיש", "ק\"ו", "אמר", "קל", "וחומר", "פריכא", "היא", "משום", "דאיכא", "למיפרך", "מה", "לסימנין", "שנשתנה", "הגוף", "תאמר", "במיתת", "אב", "שכן", "לא", "נשתנה", "הגוף"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev waysListed (years jubilee masterDeath signs : Nat) := years + jubilee + masterDeath + signs
abbrev aFortioriStands (bodyChanged fatherDeathChanges : Bool) := !bodyChanged || fatherDeathChanges

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "עמרם"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 55).take 2 = ["דריש", "לקיש"]) else
  if p = «rav-safra» then decide ((words.drop 49).take 2 = ["כדרב", "ספרא"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-amram» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 6).take 8 = ["היוצא", "בשנים", "וביובל", "ובמיתת", "האדון", "ואמה", "העבריה", "בסימנים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → waysListed a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold waysListed
  omega

theorem consequence (f : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 70).take 4 = ["מה", "לסימנין", "שנשתנה", "הגוף"]) ∧
    (aFortioriStands true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SeveranceGiftsListed
