import VerifiedTalmud.Catalog
/-! 62b:3–4. Rava permits the scholar to say it, because he means only to drive the lion away. The first flag marks a scholar, the second a statement made only to evade the tax. Ravina objected; Rav Ashi answered that most wood is given for heating. The first flag marks a sale to the temple, the second that most wood goes for heating. -/
namespace Talmud.WoodSoldToTheFireTemple
open Catalog

def paragraph3 : List String := ["ואמר", "רבא", "שרי", "ליה", "לצורבא", "מרבנן", "למימר", "עבדא", "דנורא", "אנא", "לא", "יהיבנא", "אכרגא", "מ\"ט", "לאברוחי", "אריא", "מיניה", "קאמר"]
def paragraph4 : List String := ["רב", "אשי", "הוה", "ליה", "ההוא", "אבא", "זבניה", "לבי", "נורא", "א\"ל", "רבינא", "לרב", "אשי", "האיכא", "(ויקרא", "יט,", "יד)", "לפני", "עור", "לא", "תתן", "מכשול", "א\"ל", "רוב", "עצים", "להסקה", "ניתנו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev maySayFireServant (scholar onlyToEvade : Bool) := scholar && onlyToEvade
abbrev stumblingBlock (soldToTemple mostForHeating : Bool) := soldToTemple && !mostForHeating

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 19).take 1 = ["אשי"]) else
  if p = «ravina-(i)» then decide ((words.drop 28).take 1 = ["רבינא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 14).take 4 = ["לאברוחי", "אריא", "מיניה", "קאמר"]) ∧
    (maySayFireServant true true = true ∧ maySayFireServant false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 41).take 4 = ["רוב", "עצים", "להסקה", "ניתנו:"]) ∧
    (stumblingBlock s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WoodSoldToTheFireTemple
