import VerifiedTalmud.Catalog
/-! 39a:10–11. The first flag says the outer gums were nicked or worn down, the second that the inner ones were uprooted; either is a blemish. The flag says the spot lies at the “twins” or inward; he does not examine there, as the mishna and the baraita report. Rabbi Yehoshua ben Kafuzai, cited in the baraita, has no catalog entry. -/
namespace Talmud.NotExaminingBeyondTheTwins
open Catalog

def paragraph10 : List String := ["מתני׳", "חוטין", "החיצונות", "שנפגמו", "ושנגממו", "הפנימים", "שנעקרו", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "אין", "בודקין", "מן", "התיומת", "ולפנים", "ואף", "לא", "את", "התיומת:"]
def paragraph11 : List String := ["גמ׳", "ת\"ר", "התיומת", "איזהו", "תיומת", "מן", "התיומת", "ולפנים", "ותיומת", "עצמה", "כלפנים", "רבי", "יהושע", "בן", "קפוצאי", "אומר", "אין", "שוחטין", "אלא", "על", "החיצונות", "בלבד", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "אין", "משגיחין", "על", "התיומת", "כל", "עיקר"]

def words : List String := paragraph10 ++ paragraph11
abbrev examined (p : Person) (insideTwins : Bool) : Bool := if p = «rabbi-hanina-b-antigonos» then !insideTwins else true
abbrev blemish (outerNicked innerUprooted : Bool) : Bool := outerNicked || innerUprooted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 7).take 4 = ["רבי", "חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 1).take 6 = ["חוטין", "החיצונות", "שנפגמו", "ושנגממו", "הפנימים", "שנעקרו"]) ∧
    (blemish a b = true ↔ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 48).take 6 = ["אין", "משגיחין", "על", "התיומת", "כל", "עיקר"]) ∧
    (examined «rabbi-hanina-b-antigonos» b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NotExaminingBeyondTheTwins
