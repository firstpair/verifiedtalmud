import VerifiedTalmud.Catalog
/-! 58b:5. Formed, nourished, sustained and gathered are four past acts; raising the dead is one future act. The flags record graves of Israel and the conclusion Mar son of Ravina adds in the name of Rav Naḥman. For graves of idolaters a verse is said instead. -/
namespace Talmud.BlessingAtTheGravesOfIsrael
open Catalog

def words : List String := ["ת\"ר", "הרואה", "קברי", "ישראל", "אומר", "ברוך", "אשר", "יצר", "אתכם", "בדין", "וזן", "אתכם", "בדין", "וכלכל", "אתכם", "בדין", "ואסף", "אתכם", "בדין", "ועתיד", "להקימכם", "בדין", "מר", "בריה", "דרבינא", "מסיים", "בה", "משמיה", "דרב", "נחמן", "ויודע", "מספר", "כולכם", "והוא", "עתיד", "להחיותכם", "ולקיים", "אתכם", "ברוך", "מחיה", "המתים", "קברי", "עובדי", "כוכבים", "אומר", "(ירמיהו", "נ,", "יב)", "בושה", "אמכם", "וגו'"]

abbrev judgments (past future : Nat) : Nat := past + future
abbrev endsWithRevival (israelGraves marAddition : Bool) := israelGraves && marAddition

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 22).take 4 = ["מר", "בריה", "דרבינא", "מסיים"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 27).take 3 = ["משמיה", "דרב", "נחמן"]) else
  false

theorem textualCase (p f : Nat) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 7 = ["אשר", "יצר", "אתכם", "בדין", "וזן", "אתכם", "בדין"]) ∧
    (p = 4 → f = 1 → judgments p f = 5) := by
  refine ⟨by decide, ?_⟩
  unfold judgments
  omega

theorem consequence (g m : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 38).take 3 = ["ברוך", "מחיה", "המתים"]) ∧
    (endsWithRevival g m = true ↔ g = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

end Talmud.BlessingAtTheGravesOfIsrael
