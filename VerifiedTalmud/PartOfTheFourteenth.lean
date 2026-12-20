import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:8. Read the contrast with the thirteenth as availability during a proper part of the day. Use morning and later hours as the two blocks discussed in the objection to Rabbi Yehoshua. Follow the question into Rabbi Yoḥanan’s interpretation. An eligible morning would turn partial eligibility into eligibility throughout the day. No independent rule for other offerings is inferred. -/
namespace Talmud.PartOfTheFourteenth
open Catalog

def words : List String := ["ואם", "איתא", "כולו", "ראוי", "הוא"]
def context12ap7 : List String := ["ועוד", "השיב", "רבי", "תחת", "בן", "בתירא", "לדברי", "רבי", "יהושע", "לא", "אם", "אמרת", "בשלשה", "עשר", "שאין", "מקצתו", "ראוי", "תאמר", "בארבעה", "עשר", "שמקצתו", "ראוי"]
def context12ap9 : List String := ["אלא", "א\"ר", "יוחנן", "פוסל", "היה", "בן", "בתירא", "בפסח", "ששחטו", "בארבעה", "עשר", "שחרית", "בין", "לשמו", "בין", "שלא", "לשמו", "הואיל", "ומקצתו", "ראוי"]


def someTime (morning later : Bool) := morning || later
def wholeDay (morning later : Bool) := morning && later

def inPassage (p : Person) : Bool :=
  if p = «ben-beteira-paschal-offering» then decide ((context12ap7.drop 4).take 2 = ["בן", "בתירא"]) else
  if p = «rabi» then decide ((context12ap7.drop 1).take 2 = ["השיב", "רבי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context12ap7.drop 7).take 2 = ["רבי", "יהושע"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context12ap9.drop 2).take 1 = ["יוחנן"]) else
  false

theorem partAndWhole (m a : Bool) :
    (inPassage «ben-beteira-paschal-offering» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context12ap7.drop 14).take 3 = ["שאין", "מקצתו", "ראוי"] ∧
     (context12ap7.drop 18).take 4 = ["בארבעה", "עשר", "שמקצתו", "ראוי"] ∧
     (words.drop 0).take 5 = ["ואם", "איתא", "כולו", "ראוי", "הוא"]) ∧
    ((someTime m a = true ∧ wholeDay m a = false) ↔ m ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

theorem morningExcluded (m : Bool) :
    (inPassage «ben-beteira-paschal-offering» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 3 = ["כולו", "ראוי", "הוא"]) ∧
    ((someTime m true = true ∧ wholeDay m true = false) ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PartOfTheFourteenth
