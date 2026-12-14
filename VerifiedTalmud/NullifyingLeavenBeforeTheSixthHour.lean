import VerifiedTalmud.Catalog
/-! 6b:15–17. Hours are counted from daybreak of the fourteenth of Nisan. Rabbi Elazar lists leaven from the sixth hour on among things not in a person’s possession; nullification then has no effect. Rava’s decree concerns a cake found later, when it can no longer be nullified. The Gemara asks why one should not nullify in the fourth or fifth hour, which are before the prohibition and so still within his power; its answer (he may be negligent) concerns practice, not power. -/
namespace Talmud.NullifyingLeavenBeforeTheSixthHour
open Catalog

def paragraph15 : List String := ["אמר", "רבא", "גזירה", "שמא", "ימצא", "גלוסקא", "יפה", "ודעתיה", "עילויה", "וכי", "משכחת", "ליה", "לבטליה"]
def paragraph16 : List String := ["דילמא", "משכחת", "ליה", "לבתר", "איסורא", "ולאו", "ברשותיה", "קיימא", "ולא", "מצי", "מבטיל", "דא\"ר", "אלעזר", "שני", "דברים", "אינן", "ברשותו", "של", "אדם", "ועשאן", "הכתוב", "כאילו", "ברשותו", "ואלו", "הן", "בור", "ברשות", "הרבים", "וחמץ", "משש", "שעות", "ולמעלה"]
def paragraph17 : List String := ["וניבטליה", "בארבע", "וניבטליה", "בחמש", "כיון", "דלאו", "זמן", "איסורא", "הוא", "ולאו", "זמן", "ביעורא", "הוא", "דילמא", "פשע", "ולא", "מבטל", "ליה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev canNullify (hour : Nat) : Bool := decide (hour < 6)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "גזירה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 25).take 3 = ["אלעזר", "שני", "דברים"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 41).take 4 = ["וחמץ", "משש", "שעות", "ולמעלה"]) ∧
    (h ≥ 6 → canNullify h = false) := by
  refine ⟨by decide, ?_⟩
  intro hh
  simp [canNullify]
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 45).take 4 = ["וניבטליה", "בארבע", "וניבטליה", "בחמש"]) ∧
    (canNullify 4 = true ∧ canNullify 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NullifyingLeavenBeforeTheSixthHour
