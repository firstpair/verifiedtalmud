import VerifiedTalmud.Catalog
/-! 16a:10–11. The flags mark that the first consecration still holds and that the building or curtains stand. Making curtains suggests that, on this view, the place needs a structure. Offerings are brought even without a Temple, because the first consecration sanctified for its time and for the future. -/
namespace Talmud.CurtainsForTheSanctuary
open Catalog

def paragraph10 : List String := ["תנאי", "היא", "דתניא", "א\"ר", "אליעזר", "שמעתי", "כשהיו", "בונין", "בהיכל", "עשו", "קלעים", "להיכל", "וקלעים", "לעזרות", "אלא", "שבהיכל", "בונין", "מבחוץ", "ובעזרות", "בונין", "מבפנים"]
def paragraph11 : List String := ["אמר", "רבי", "יהושע", "שמעתי", "שמקריבין", "אף", "על", "פי", "שאין", "בית", "אוכלין", "קדשי", "קדשים", "אע\"פ", "שאין", "קלעים", "קדשים", "קלים", "ומעשר", "שני", "אע\"פ", "שאין", "חומה", "מפני", "שקדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא", "לאו", "מכלל", "דר'", "אליעזר", "סבר", "לא", "קידשה", "לעתיד", "לבא"]

def words : List String := paragraph10 ++ paragraph11
abbrev permitted (firstConsecrationLasts structureStands : Bool) := firstConsecrationLasts || structureStands

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["א\"ר", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 21).take 3 = ["אמר", "רבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 5 = ["עשו", "קלעים", "להיכל", "וקלעים", "לעזרות"]) ∧
    (permitted false true = true ∧ permitted false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 6 = ["שמקריבין", "אף", "על", "פי", "שאין", "בית"] ∧
     (words.drop 45).take 7 = ["שקדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא"]) ∧
    (permitted true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CurtainsForTheSanctuary
