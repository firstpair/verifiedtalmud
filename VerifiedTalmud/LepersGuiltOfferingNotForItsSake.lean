import VerifiedTalmud.Catalog
/-! 90a:1–2. If the guilt offering was slaughtered not for its sake, or its blood was not placed on the thumbs, it goes up as a burnt offering and another guilt offering is needed; the flags mark the two defects. Rabbi Yoḥanan’s; anyone the model marks as supported is he. -/
namespace Talmud.LepersGuiltOfferingNotForItsSake
open Catalog

def paragraph1 : List String := ["אי", "לא", "חזו", "לעולת", "חובה", "קרבי", "לעולת", "נדבה", "אלא", "הכא", "אי", "לא", "מוקמית", "ליה", "במילתיה", "אשם", "נדבה", "מי", "איכא"]
def paragraph2 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "אשם", "מצורע", "ששחטו", "שלא", "לשמו", "או", "שלא", "נתן", "מדמו", "על", "גבי", "בהונות", "הרי", "זו", "עולה", "לגבי", "מזבח", "וטעון", "נסכים", "וצריך", "אשם", "אחר", "להתירו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsAnother (notForSake missedThumbs : Bool) : Bool := notForSake || missedThumbs
abbrev supported (p : Person) : Bool := decide (p = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 3 = ["וצריך", "אשם", "אחר"]) ∧
    (needsAnother true m = true ∧ needsAnother false true = true ∧ needsAnother false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 4 = ["תניא", "כוותיה", "דרבי", "יוחנן"]) ∧
    (∀ p : Person, supported p = true → p = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.LepersGuiltOfferingNotForItsSake
