import VerifiedTalmud.Catalog
/-! 86b:14. Rabbah compares Rabbi Yehuda and Rabbi Ḥananya ben Akavya. The four-by-four space specified for the balcony fits along its sides precisely when the shorter side measures at least four cubits. A two-by-eight rectangle has the same area as the specified square but cannot accommodate a four-by-four square parallel to its sides. This is a geometric comparison. -/
namespace Talmud.BalconyFourByFour
open Catalog

def words : List String := ["אמר", "רבה", "ר'", "יהודה", "ור'", "חנניא", "בן", "עקביא", "אמרו", "דבר", "אחד", "ר'", "יהודה", "הא", "דאמרן", "ר'", "חנניא", "בן", "עקביא", "(דתנן)", "ר'", "חנניא", "בן", "עקביא", "אומר", "גזוזטרא", "שיש", "בה", "ארבע", "אמות", "על", "ארבע", "אמות"]

def fits (width length : Nat) := 4 ≤ width ∧ 4 ≤ length

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «rabbi-hananyah-b-akabia» then decide ((words.drop 5).take 3 = ["חנניא", "בן", "עקביא"]) else
  false

theorem textualCase (w l : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-hananyah-b-akabia» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבה"] ∧
     (words.drop 21).take 12 = ["חנניא", "בן", "עקביא", "אומר", "גזוזטרא", "שיש", "בה", "ארבע", "אמות", "על", "ארבע", "אמות"]) ∧
    (fits w l ↔ 4 ≤ min w l) := by
  refine ⟨by decide, ?_⟩
  unfold fits
  omega

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-hananyah-b-akabia» = true ∧
     (words.drop 28).take 5 = ["ארבע", "אמות", "על", "ארבע", "אמות"]) ∧
    (2*8 = 4*4 ∧ fits 4 4 ∧ ¬ fits 2 8) := by
  refine ⟨by decide, ?_⟩
  simp [fits]

end Talmud.BalconyFourByFour
