import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15b:6. The flags mark that the person speaks and that he hears. In the baraita of Rabbi Yehuda son of Rabbi Shimon ben Pazi, one who speaks but does not hear separates teruma at the outset, so hearing makes no difference. The flags mark that the deaf man’s reading is after the fact and that one follows Rabbi Yehuda. Then the reading counts; at the outset it does not. Rabbi Yehuda (כר״י) is left unnamed since the abbreviation alone does not settle him. -/
namespace Talmud.DeafWhoSpeaksSeparatesTeruma
open Catalog

def words : List String := ["במאי", "אוקימתא", "כר\"י", "ודיעבד", "אין", "לכתחלה", "לא", "אלא", "הא", "דתני", "ר\"י", "בריה", "דר'", "שמעון", "בן", "פזי", "חרש", "המדבר", "ואינו", "שומע", "תורם", "לכתחלה"]

abbrev mayTithe (speaks hears : Bool) : Bool := speaks
abbrev readingValid (afterTheFact followsYehuda : Bool) : Bool := afterTheFact && followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((words.drop 11).take 5 = ["בריה", "דר'", "שמעון", "בן", "פזי"]) else
  false

theorem textualCase (s h : Bool) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     (words.drop 16).take 6 = ["חרש", "המדבר", "ואינו", "שומע", "תורם", "לכתחלה"]) ∧
    (mayTithe s h = mayTithe s false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (a y : Bool) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     (words.drop 3).take 4 = ["ודיעבד", "אין", "לכתחלה", "לא"]) ∧
    (readingValid a y = true ↔ a = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases y <;> decide

end Talmud.DeafWhoSpeaksSeparatesTeruma
