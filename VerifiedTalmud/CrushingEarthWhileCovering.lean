import VerifiedTalmud.Catalog
/-! 8b:4, 8b:5–6, 8b:7. After Rabba’s distinction and the reference to Rabbi Abba about making a hollow, the proposed explanation moves to crushing. For a single prohibition and simultaneous performance it depends entirely on a certain positive obligation. The objection requires actual fulfillment at the time of the prohibited act. Crushing while covering meets that timing condition. Crushing in advance would fail even in a certain case. A second positive duty blocks this displacement argument even under perfect timing. Rava turns instead to what the person had in mind when preparing ashes. Under the assumed ordinary intention only a certain use was envisaged. -/
namespace Talmud.CrushingEarthWhileCovering
open Catalog

def paragraph4 : List String := ["אלא", "ספק", "מאי", "טעמא", "דלמא", "עביד", "כתישה", "ודאי", "נמי", "נגזור", "משום", "כתישה", "ודאי", "כי", "קא", "עביד", "כתישה", "אתי", "עשה", "ודחי", "את", "לא", "תעשה"]
def paragraph5 : List String := ["אימר", "דאמרינן", "אתי", "עשה", "ודחי", "את", "לא", "תעשה", "כגון", "מילה", "בצרעת", "א\"נ", "סדין", "בציצית"]
def paragraph6 : List String := ["דבעידנא", "דקא", "מעקר", "לאו", "קא", "מוקים", "לעשה", "הכא", "בעידנא", "דקא", "מעקר", "לאו", "לא", "מוקים", "עשה", "הא", "לא", "קשיא", "דבהדי", "דכתיש", "קא", "מכסי"]
def paragraph7 : List String := ["סוף", "סוף", "יום", "טוב", "עשה", "ולא", "תעשה", "הוא", "ואין", "עשה", "דוחה", "את", "לא", "תעשה", "ועשה"]
def context8bp2 : List String := ["אלא", "אמר", "רבה", "אפר", "כירה", "מוכן", "לודאי", "ואין", "מוכן", "לספק"]
def context8bp3 : List String := ["לספק", "מאי", "טעמא", "לא", "דקא", "עביד", "גומא", "ודאי", "נמי", "קא", "עביד", "גומא", "אלא", "כדר'", "אבא", "הכא", "נמי", "כדר'", "אבא"]
def context8bp8 : List String := ["אלא", "אמר", "רבא", "אפר", "כירה", "דעתו", "לודאי", "ואין", "דעתו", "לספק"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7

def displace (certain simultaneous secondDuty : Bool) := certain && simultaneous && !secondDuty
def prepared (expected certain : Bool) := expected || certain

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context8bp2.drop 1).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-abba» then decide ((context8bp3.drop 14).take 1 = ["אבא"]) else
  if p = «rava» then decide ((context8bp8.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem initial (certain simultaneous other : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 1).take 6 = ["ספק", "מאי", "טעמא", "דלמא", "עביד", "כתישה"] ∧
     (words.drop 12).take 11 = ["ודאי", "כי", "קא", "עביד", "כתישה", "אתי", "עשה", "ודחי", "את", "לא", "תעשה"]) ∧
    (displace certain true false = certain ∧ displace false simultaneous other = false) := by
  refine ⟨by decide, ?_⟩
  cases certain <;> cases simultaneous <;> cases other <;> decide

theorem simultaneous (same : Bool) :
    ((words.drop 31).take 6 = ["כגון", "מילה", "בצרעת", "א\"נ", "סדין", "בציצית"] ∧
     (words.drop 55).take 4 = ["דבהדי", "דכתיש", "קא", "מכסי"]) ∧
    (displace true same false = true ↔ same = true) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem festival (certain same : Bool) :
    (inPassage «rava» = true ∧
     (context8bp8.drop 5).take 5 = ["דעתו", "לודאי", "ואין", "דעתו", "לספק"] ∧
     (words.drop 61).take 13 = ["יום", "טוב", "עשה", "ולא", "תעשה", "הוא", "ואין", "עשה", "דוחה", "את", "לא", "תעשה", "ועשה"]) ∧
    (displace certain same true = false ∧ prepared false certain = certain) := by
  refine ⟨by decide, ?_⟩
  cases certain <;> cases same <;> decide

end Talmud.CrushingEarthWhileCovering
