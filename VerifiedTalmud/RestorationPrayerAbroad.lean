import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 57b:20. Rabbi Shimon ben Elazar extends the petition for a change of heart beyond the Land.
MODEL: Compare required petitions over qualifying sightings at home and abroad. Count requirements, not actual recitations.
-/
namespace Talmud.RestorationPrayerAbroad
open Catalog

def test (v : Person) (home abroad required : Nat) (extended : Prop) := v=«rabbi-shimon-b-elazar» ∧ (extended ∧ required=home+abroad ∨ ¬extended ∧ required=home)

def attribution20 : List String := ["מקום", "שנעקרה", "ממנו", "עבודת", "גלולים:", "תנו", "רבנן", "הרואה", "מרקוליס", "אומר", "ברוך", "שנתן", "ארך", "אפים", "לעוברי", "רצונו", "מקום", "שנעקרה", "ממנו", "עבודת", "כוכבים", "אומר", "ברוך", "שעקר", "עכו\"ם", "מארצנו", "וכשם", "שנעקרה", "ממקום", "זה", "כן", "תעקר", "מכל", "מקומות", "ישראל", "והשב", "לב", "עובדיהם", "לעבדך", "ובח\"ל", "אין", "צריך", "לומר", "והשב", "לב", "עובדיהם", "לעבדך", "מפני", "שרובה", "עובדי", "כוכבים", "רשב\"א", "אומר", "אף", "בחוץ", "לארץ", "צריך", "לומר", "כן", "מפני", "שעתידים", "להתגייר", "שנאמר", "(צפניה", "ג,", "ט)", "אז", "אהפוך", "אל", "עמים", "שפה", "ברורה"]

def participant (p : Person) : Bool :=
  if p = «zephaniah» then decide ((attribution20.drop 63).take 1 = ["(צפניה"]) else
  false

theorem criterion (h a b c : Nat) (k : test «rabbi-shimon-b-elazar» h a b False) (q : test «rabbi-shimon-b-elazar» h a c True) :
    (participant «zephaniah» = true) ∧
    (c-b=a ∧ (b=c ↔ a=0)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (h a b c : Nat) (k : test «rabbi-shimon-b-elazar» h a b False) (q : test «rabbi-shimon-b-elazar» h a c True) :
    (participant «zephaniah» = true) ∧
    (b<c ∧ c≤2*b ↔ 0<a ∧ a≤h) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.RestorationPrayerAbroad
