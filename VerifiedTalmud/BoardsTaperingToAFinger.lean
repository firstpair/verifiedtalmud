import VerifiedTalmud.Catalog
/-! 98b:2. Measure in fingerbreadths and take a cubit as twenty-four of them; the text gives only "a cubit" and "a finger". Measure in cubits. -/
namespace Talmud.BoardsTaperingToAFinger
open Catalog

def words : List String := ["ת\"ר", "קרשים", "מלמטן", "עוביין", "אמה", "ומלמעלן", "כלין", "והולכין", "עד", "כאצבע", "שנאמר", "(שמות", "כו,", "כד)", "יהיו", "תמים", "על", "ראשו", "ולהלן", "הוא", "אומר", "(יהושע", "ג,", "טז)", "תמו", "נכרתו", "דברי", "רבי", "יהודה", "רבי", "נחמיה", "אומר", "כשם", "שמלמטן", "עוביין", "אמה", "כך", "מלמעלן", "עוביין", "אמה", "שנאמר", "יחדיו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 29).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase (bottom top : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 2).take 8 = ["מלמטן", "עוביין", "אמה", "ומלמעלן", "כלין", "והולכין", "עד", "כאצבע"]) ∧
    (bottom = 24 → top = 1 → top < bottom) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (bottom top : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 32).take 8 = ["כשם", "שמלמטן", "עוביין", "אמה", "כך", "מלמעלן", "עוביין", "אמה"]) ∧
    (bottom = 1 → top = bottom → top = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BoardsTaperingToAFinger
