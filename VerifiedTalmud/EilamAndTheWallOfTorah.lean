import VerifiedTalmud.Catalog
/-! 87a:7–8. The flags mark that the community merited to learn and that it merited to teach. Rabbi Yoḥanan says it is Eilam, which merited to learn but not to teach. The flag marks the reading of the wall as the Torah. Rabbi Yoḥanan reads it so, with the towers as Torah scholars; Rava reads the wall as the community of Israel and the towers as synagogues and study halls. -/
namespace Talmud.EilamAndTheWallOfTorah
open Catalog

def paragraph7 : List String := ["(שיר", "השירים", "ח,", "ח)", "אחות", "לנו", "קטנה", "ושדים", "אין", "לה", "א\"ר", "יוחנן", "זו", "עילם", "שזכתה", "ללמוד", "ולא", "זכתה", "ללמד"]
def paragraph8 : List String := ["(שיר", "השירים", "ח,", "י)", "אני", "חומה", "ושדי", "כמגדלות", "אמר", "רבי", "יוחנן", "אני", "חומה", "זו", "תורה", "ושדי", "כמגדלות", "אלו", "תלמידי", "חכמים", "ורבא", "אמר", "אני", "חומה", "זו", "כנסת", "ישראל", "ושדי", "כמגדלות", "אלו", "בתי", "כנסיות", "ובתי", "מדרשות"]

def words : List String := paragraph7 ++ paragraph8
abbrev eilamFits (p : Person) (learned taught : Bool) : Bool := decide (p = «rabbi-yochanan-b-napacha») && learned && !taught
abbrev wallReading (torah : Bool) : Person := if torah then «rabbi-yochanan-b-napacha» else «rava»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rava» then decide ((words.drop 39).take 1 = ["ורבא"]) else
  false

theorem textualCase (l t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 7 = ["זו", "עילם", "שזכתה", "ללמוד", "ולא", "זכתה", "ללמד"]) ∧
    (eilamFits «rabbi-yochanan-b-napacha» l t = true ↔ l = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 4 = ["אני", "חומה", "זו", "תורה"]) ∧
    (wallReading true = «rabbi-yochanan-b-napacha» ∧ wallReading false = «rava») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EilamAndTheWallOfTorah
