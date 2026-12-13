import VerifiedTalmud.Catalog
/-! 48b:12–13. In the teaching cited for Rabbi Neḥemya, represent a true incision and preservation of the entire material as separate requirements. Among all outcomes one alone meets both. The proposed solution permits an initial mark because the final state is different. Neither a test of incision alone nor a test of loss alone can classify all four possible combinations. -/
namespace Talmud.NehemiahAndTheTwoRequirementsForEngraving
open Catalog

def paragraph12 : List String := ["ור'", "נחמיה", "שמיר", "למאי", "אתא", "מיבעי", "ליה", "לכדתניא", "אבנים", "הללו", "אין", "כותבין", "אותן", "בדיו", "משום", "שנאמר", "(שמות", "כח,", "יא)", "פתוחי", "חותם", "ואין", "מסרטין", "עליהם", "באיזמל", "משום", "שנאמר", "במלואותם"]
def paragraph13 : List String := ["אלא", "כותב", "עליהם", "בדיו", "ומראה", "להן", "שמיר", "מבחוץ", "והן", "נבקעות", "מאליהן", "כתאינה", "זו", "שנבקעת", "בימות", "החמה", "ואינה", "חסירה", "כלום", "וכבקעה", "זו", "שנבקעת", "בימות", "הגשמים", "ואינה", "חסירה", "כלום"]

def words : List String := paragraph12 ++ paragraph13
def complies (cut lost : Bool) := cut && !lost

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 1).take 1 = ["נחמיה"]) else
  false

theorem textualCase (c l : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 10).take 4 = ["אין", "כותבין", "אותן", "בדיו"] ∧
     (words.drop 19).take 2 = ["פתוחי", "חותם"] ∧
     (words.drop 21).take 4 = ["ואין", "מסרטין", "עליהם", "באיזמל"] ∧
     (words.drop 27).take 1 = ["במלואותם"]) ∧
    (complies c l = true ↔ (c,l) = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 28).take 4 = ["אלא", "כותב", "עליהם", "בדיו"] ∧
     (words.drop 36).take 3 = ["והן", "נבקעות", "מאליהן"] ∧
     (words.drop 44).take 3 = ["ואינה", "חסירה", "כלום"]) ∧
    ((¬ ∃ f : Bool → Bool, ∀ c l, f c = complies c l) ∧ (¬ ∃ g : Bool → Bool, ∀ c l, g l = complies c l)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨f,h⟩; have e := (h true false).symm.trans (h true true); contradiction
  · rintro ⟨g,h⟩; have e := (h true false).symm.trans (h false false); contradiction

end Talmud.NehemiahAndTheTwoRequirementsForEngraving
