import VerifiedTalmud.Catalog
/-! 127b:1–2. The first flag selects Rabbi Meir, the second that the animal was slaughtered. Rabbi Meir says the blood prepares it; Rabbi Shimon says it does not. The first flag selects Rabbi Meir, the second that the animal died. For Rabbi Meir the limb imparts impurity as a limb from the living; Rabbi Shimon declares it pure. -/
namespace Talmud.BloodOfSlaughterPrepares
open Catalog

def paragraph1 : List String := ["נשחטה", "הבהמה", "הוכשרו", "בדמיה", "דברי", "רבי", "מאיר", "רבי", "שמעון", "אומר", "לא", "הוכשרו"]
def paragraph2 : List String := ["מתה", "הבהמה", "הבשר", "צריך", "הכשר", "האבר", "מטמא", "משום", "אבר", "מן", "החי", "ואינו", "מטמא", "משום", "אבר", "נבלה", "דברי", "ר'", "מאיר", "ור'", "שמעון", "מטהר:"]

def words : List String := paragraph1 ++ paragraph2
abbrev prepared (meirView slaughtered : Bool) : Bool := meirView && slaughtered
abbrev limbImpure (meirView died : Bool) : Bool := meirView && died

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 4 = ["דברי", "רבי", "מאיר", "רבי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 4 = ["רבי", "שמעון", "אומר", "לא"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["נשחטה", "הבהמה", "הוכשרו", "בדמיה"]) ∧
    (prepared true true = true ∧ prepared false s = false ∧ (prepared m s = true ↔ m = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (m d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 11 = ["האבר", "מטמא", "משום", "אבר", "מן", "החי", "ואינו", "מטמא", "משום", "אבר", "נבלה"]) ∧
    (limbImpure false d = false ∧ (limbImpure m d = true ↔ m = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

end Talmud.BloodOfSlaughterPrepares
