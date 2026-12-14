import VerifiedTalmud.Catalog
/-! 18b:20. The flags mark following Rabbi Eliezer and the mother bearing the name “burnt offering”. The Hebrew reads רבי אליעזר, taken as Rabbi Eliezer ben Hyrcanus. Only there does the mother carry the name “burnt offering”; without it the offspring is not offered even for Rabbi Eliezer. -/
namespace Talmud.OffspringOfFemaleBurntOffering
open Catalog

def words : List String := ["רבא", "אמר", "עד", "כאן", "לא", "קאמר", "ר'", "אליעזר", "הוא", "עצמו", "יקרב", "עולה", "אלא", "במפריש", "נקבה", "לעולה", "דאיכא", "שם", "עולה", "על", "אמו"]

abbrev offspringOffered (followsEliezer motherNamedBurnt : Bool) := followsEliezer && motherNamedBurnt

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "עד"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 3 = ["ר'", "אליעזר", "הוא"]) else
  false

theorem textualCase (e m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 4 = ["הוא", "עצמו", "יקרב", "עולה"]) ∧
    (offspringOffered e m = true ↔ e = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 9 = ["אלא", "במפריש", "נקבה", "לעולה", "דאיכא", "שם", "עולה", "על", "אמו"]) ∧
    (offspringOffered e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OffspringOfFemaleBurntOffering
