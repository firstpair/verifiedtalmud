import VerifiedTalmud.Catalog
/-! 12b:5. Seventeen jubilees of fifty years each are eight hundred fifty years. If the Temple was destroyed at the start of a jubilee (offset 0 in the cycle), the fourteenth year after the city was struck, which Ezekiel marks as a jubilee, would not be at a jubilee start. -/
namespace Talmud.SeventeenJubileesInTheLand
open Catalog

def words : List String := ["אי", "ר'", "יהודה", "בראשונה", "לא", "משכחת", "לה", "דתניא", "שבעה", "עשר", "יובלות", "מנו", "ישראל", "משנכנסו", "לארץ", "ועד", "שיצאו", "ואי", "אתה", "יכול", "לומר", "משעה", "שנכנסו", "מנו", "שאם", "אתה", "אומר", "כן", "נמצא", "בית", "חרב", "בתחילת", "יובל", "ואי", "אתה", "מוצא", "(יחזקאל", "מ,", "א)", "בארבע", "עשרה", "שנה", "אחר", "אשר", "הוכתה", "העיר"]

abbrev jubileeYears (jubilees length : Nat) : Nat := jubilees * length
abbrev atJubileeStart (start offset : Nat) : Bool := decide ((start + offset) % 50 = 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (l : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 5 = ["שבעה", "עשר", "יובלות", "מנו", "ישראל"]) ∧
    (l = 50 → jubileeYears 17 l = 850) := by
  refine ⟨by decide, ?_⟩
  unfold jubileeYears
  omega

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 7 = ["בארבע", "עשרה", "שנה", "אחר", "אשר", "הוכתה", "העיר"]) ∧
    (atJubileeStart 0 14 = false ∧ atJubileeStart 0 50 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeventeenJubileesInTheLand
