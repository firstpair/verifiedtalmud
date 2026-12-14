import VerifiedTalmud.Catalog
/-! 80b:19. No, even if baked from a se’a of flour, since it is a slice. Rabbi Eliezer appears only abbreviated and is not named here. It may be used, because it is whole, however small. -/
namespace Talmud.SliceOfASeahLoafOrAWholeIssarLoaf
open Catalog

def words : List String := ["מתני׳", "בכל", "מערבין", "ומשתתפין", "חוץ", "מן", "המים", "ומן", "המלח", "דברי", "ר\"א", "רבי", "יהושע", "אומר", "ככר", "הוא", "עירוב", "אפילו", "מאפה", "סאה", "והוא", "פרוסה", "אין", "מערבין", "בה", "ככר", "כאיסר", "והוא", "שלם", "מערבין", "בו:"]

abbrev validLoaf (whole : Bool) (seahsOfDough : Nat) : Bool := whole

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 12).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 17).take 7 = ["אפילו", "מאפה", "סאה", "והוא", "פרוסה", "אין", "מערבין"]) ∧
    (validLoaf false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 5 = ["ככר", "כאיסר", "והוא", "שלם", "מערבין"]) ∧
    (validLoaf true 0 = true ∧ validLoaf false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SliceOfASeahLoafOrAWholeIssarLoaf
