import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 22a:20-21. The reply separates Rav’s prenatal announcement from Yoḥanan’s difficult matchmaking by first and second unions.
MODEL: Record scope of each explanation on these two unions only. Place announcement and formation on a whole-day timeline.
-/
namespace Talmud.MatchAnnouncementScope
open Catalog

def test (v : Person) (second : Prop) (voice formed : Nat) := v=«rav» ∧ ¬second ∧ voice+40=formed ∨ v=«rabbi-yochanan-b-napacha» ∧ second

def attribution20 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "קשה", "לזווגם", "כקריעת", "ים", "סוף", "שנאמר", "(תהלים", "סח,", "ז)", "אלהים", "מושיב", "יחידים", "ביתה", "מוציא", "אסירים", "בכושרות", "(אל", "תיקרי", "מוציא", "אסירים", "אלא", "כמוציא", "אסירים", "אל", "תיקרי", "בכושרות", "אלא", "בכי", "ושירות)"]
def attribution21 : List String := ["איני", "והאמר", "רב", "יהודה", "אמר", "רב", "ארבעים", "יום", "קודם", "יצירת", "הולד", "בת", "קול", "יוצאת", "ואומרת", "בת", "פלוני", "לפלוני", "לא", "קשיא", "הא", "בזווג", "ראשון", "הא", "בזווג", "שני"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution20.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution21.drop 2).take 2 = ["רב", "יהודה"]) else
  false

theorem criterion (s : Prop) (v f : Nat) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((test «rav» s v f ∨ test «rabbi-yochanan-b-napacha» s v f) ∧ (test «rav» (¬s) v f ∨ test «rabbi-yochanan-b-napacha» (¬s) v f) ↔ v+40=f) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s : Prop) (v f : Nat) (_h : test «rav» s v f ∨ test «rabbi-yochanan-b-napacha» s v f) (_k : f<40) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (s ∧ ¬test «rav» s v f) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.MatchAnnouncementScope
