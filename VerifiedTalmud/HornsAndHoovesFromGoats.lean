import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25b:4. “All work of goats” includes what comes from goats and from other animals; the first flag marks an animal source, the second a bird. Birds: vessels from birds are excluded whatever else is true. -/
namespace Talmud.HornsAndHoovesFromGoats
open Catalog

def words : List String := ["מכלל", "דכלי", "עצם", "מקבלי", "טומאה", "אין", "דתניא", "רבי", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "אומר", "מה", "תלמוד", "לומר", "(במדבר", "לא,", "כ)", "וכל", "מעשה", "עזים", "תתחטאו", "להביא", "דבר", "הבא", "מן", "העזים", "מן", "הקרנים", "ומן", "הטלפים", "שאר", "בהמה", "וחיה", "מנין", "תלמוד", "לומר", "וכל", "מעשה", "א\"כ", "מה", "ת\"ל", "עזים", "פרט", "לעופות:"]

abbrev susceptible (fromBeast fromBird : Bool) := fromBeast && !fromBird

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 8).take 3 = ["ישמעאל", "בנו", "של"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 11).take 4 = ["ר'", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (b : Bool) :
    (participant «rabbi-yohanan-b-berokah» = true) ∧
    ((inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 26).take 9 = ["להביא", "דבר", "הבא", "מן", "העזים", "מן", "הקרנים", "ומן", "הטלפים"]) ∧
    (susceptible true b = !b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (g : Bool) :
    (participant «rabbi-yohanan-b-berokah» = true) ∧
    ((inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 46).take 2 = ["עזים", "פרט"]) ∧
    (susceptible g true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.HornsAndHoovesFromGoats
