import VerifiedTalmud.Catalog
/-! 2b:32. He uses the closing phrase to separate overlapping kinship liabilities. If it is not yet assigned to the full-sister case, the two explicit half-sister cases and the broader inference disagree exactly for both parents together. The continuation assigns that phrase to the sister sharing both parents. With this express ground, the extent agrees with the broader inference while each case has an explicit basis. -/
namespace Talmud.TheSecondMentionOfSister
open Catalog

def words : List String := ["ורבנן", "אחותו", "דסיפא", "דקרא", "מאי", "עבדי", "ליה", "מיבעי", "ליה"]
def context2bp31 : List String := ["ורבי", "יצחק", "הא", "מילתא", "מנ\"ל", "נפקא", "ליה", "מן", "סיפא", "דקרא", "דכתיב", "(ויקרא", "כ,", "יז)", "ערות", "אחותו", "גלה"]
def context2bp30 : List String := ["הני", "למה", "להו", "לחלק", "הרי", "שמות", "מוחלקין", "והרי", "גופים", "מוחלקים", "אלא", "אימא", "לחלק", "על", "אחותו", "שהיא", "אחות", "אביו", "ושהיא", "אחות", "אמו"]
def context3ap1 : List String := ["לאחותו", "שהיא", "בת", "אביו", "ובת", "אמו", "לומר", "שאין", "עונשין", "מן", "הדין"]


def express (father mother extra : Bool) :=
  (father != mother) || (father && mother && extra)
def inferred (father mother : Bool) := father || mother

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((context2bp31.drop 0).take 2 = ["ורבי", "יצחק"]) else
  false

theorem otherUse (f m : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (context2bp30.drop 12).take 9 = ["לחלק", "על", "אחותו", "שהיא", "אחות", "אביו", "ושהיא", "אחות", "אמו"] ∧
     (words.drop 0).take 7 = ["ורבנן", "אחותו", "דסיפא", "דקרא", "מאי", "עבדי", "ליה"]) ∧
    (express f m false ≠ inferred f m ↔ f = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem explicitGround (f m : Bool) :
    ((context3ap1.drop 0).take 6 = ["לאחותו", "שהיא", "בת", "אביו", "ובת", "אמו"] ∧
     (context3ap1.drop 7).take 4 = ["שאין", "עונשין", "מן", "הדין"] ∧
     (words.drop 7).take 2 = ["מיבעי", "ליה"]) ∧
    (express f m true = inferred f m ∧ (express f m false ≠ express f m true ↔ f = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.TheSecondMentionOfSister
