import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PublicSpeech
open Catalog
set_option autoImplicit false

def covers (p : Person) (s h q : Prop) := p=«rav-nahman-b-yitzhak» ∧ (s ∨ (h ∧ q))

def attribution9 : List String := ["מאי", "ועוד", "ידו", "נטויה", "א\"ר", "חנן", "בר", "רבא", "הכל", "יודעין", "כלה", "למה", "נכנסה", "לחופה", "אלא", "כל", "המנבל", "פיו", "אפי'", "חותמין", "עליו", "גזר", "דין", "של", "שבעים", "שנה", "לטובה", "הופכין", "עליו", "לרעה", "אמר", "רבה", "בר", "שילא", "אמר", "רב", "חסדא", "כל", "המנבל", "את", "פיו", "מעמיקין", "לו", "גיהנם", "שנאמר", "(משלי", "כב,", "יד)", "שוחה", "עמוקה", "פי", "זרות", "רב", "נחמן", "בר", "יצחק", "אמר", "אף", "שומע", "ושותק", "שנאמר", "(משלי", "כב,", "יד)", "זעום", "ה'", "יפול", "שם"]

def participant (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((attribution9.drop 5).take 3 = ["חנן", "בר", "רבא"]) else
  if p = «rabba-bar-sheila» then decide ((attribution9.drop 31).take 3 = ["רבה", "בר", "שילא"]) else
  if p = «rav-chisda» then decide ((attribution9.drop 35).take 2 = ["רב", "חסדא"]) else
  false

theorem added (s h q : Prop) : (participant «rav-hanan-b-rabbah» = true ∧
     participant «rabba-bar-sheila» = true ∧
     participant «rav-chisda» = true) ∧
    ((covers «rav-nahman-b-yitzhak» s h q ∧ ¬s) ↔ ¬s ∧ h ∧ q) := by
  refine ⟨by decide, ?_⟩
  unfold covers at *
  grind

theorem silence (s h : Prop) : (participant «rav-hanan-b-rabbah» = true ∧
     participant «rabba-bar-sheila» = true ∧
     participant «rav-chisda» = true) ∧
    ((covers «rav-nahman-b-yitzhak» s h True ∧ ¬covers «rav-nahman-b-yitzhak» s h False) ↔ h ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  unfold covers at *
  grind

end Talmud.PublicSpeech
