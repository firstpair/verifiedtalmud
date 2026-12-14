import VerifiedTalmud.Catalog
/-! 88b:14–15. The phylactery has four compartments; adding one gives the five of the mishna. The flags mark a matter rooted in the Torah, explained by the scribes, and one where adding detracts. All three are needed. -/
namespace Talmud.FifthCompartmentElder
open Catalog

def paragraph14 : List String := ["מתני׳", "חומר", "בדברי", "סופרים", "מבדברי", "תורה", "האומר", "אין", "תפילין", "כדי", "לעבור", "על", "ד\"ת", "פטור", "חמש", "טוטפות", "להוסיף", "על", "דברי", "סופרים", "חייב:"]
def paragraph15 : List String := ["גמ׳", "אמר", "ר'", "אלעזר", "אמר", "ר'", "אושעיא", "אינו", "חייב", "אלא", "על", "דבר", "שעיקרו", "מדברי", "תורה", "ופירושו", "מדברי", "סופרים", "ויש", "בו", "להוסיף", "ואם", "הוסיף", "גורע", "ואין", "לנו", "אלא", "תפילין", "אליבא", "דרבי", "יהודה"]

def words : List String := paragraph14 ++ paragraph15
abbrev compartments (added : Nat) : Nat := 4 + added
abbrev liable (torahRoot scribalDetail addingSpoils : Bool) := torahRoot && scribalDetail && addingSpoils

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 22).take 3 = ["אמר", "ר'", "אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 25).take 3 = ["אמר", "ר'", "אושעיא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 49).take 3 = ["אליבא", "דרבי", "יהודה"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 6 = ["חמש", "טוטפות", "להוסיף", "על", "דברי", "סופרים"]) ∧
    (k = 1 → compartments k = 5) := by
  refine ⟨by decide, ?_⟩
  unfold compartments
  omega

theorem consequence (t s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 4 = ["ואין", "לנו", "אלא", "תפילין"]) ∧
    (liable true true true = true ∧ liable t s false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.FifthCompartmentElder
