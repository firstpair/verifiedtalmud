import VerifiedTalmud.Catalog
/-! 39a:13–14. View 0 is the first tanna, 1 Rabbi Yehoshua ben Kefusai and 2 Rabbi Ḥanina ben Antigonus. The flag marks inner teeth that were uprooted; the first tanna counts that as a blemish allowing slaughter. For Rabbi Yehoshua ben Kefusai such an animal may not be slaughtered for that defect but is unfit for the altar; for Rabbi Ḥanina ben Antigonus it is not even unfit. -/
namespace Talmud.InnerTeethUprooted
open Catalog

def paragraph13 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "איזהו", "הפנימית", "מן", "התיומת", "ולפנים", "ותיומת", "עצמה", "כלפנים", "בד\"א", "שנפגמו", "ושנגממו", "אבל", "נעקרו", "שוחטין"]
def paragraph14 : List String := ["ר'", "יהושע", "בן", "קפוצאי", "אומר", "אין", "שוחטין", "אלא", "על", "החיצונות", "אבל", "פנימיות", "שנעקרו", "מישחט", "עלייהו", "לא", "שחטינן", "אבל", "אפסולי", "מיפסל", "ר'", "חנינא", "בן", "אנטיגנוס", "אומר", "אין", "משגיחין", "על", "התיומת", "כל", "עיקר", "ואפי'", "איפסולי", "לא", "איפסיל"]

def words : List String := paragraph13 ++ paragraph14
abbrev slaughterFor (view : Nat) (innerUprooted : Bool) : Bool := !innerUprooted || view == 0
abbrev disqualifies (view : Nat) (innerUprooted : Bool) : Bool := innerUprooted && view != 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-kefusai» then decide ((words.drop 18).take 5 = ["ר'", "יהושע", "בן", "קפוצאי", "אומר"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 38).take 5 = ["ר'", "חנינא", "בן", "אנטיגנוס", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-kefusai» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 15).take 3 = ["אבל", "נעקרו", "שוחטין"]) ∧
    (slaughterFor 0 true = true ∧ slaughterFor 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-kefusai» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 49).take 4 = ["ואפי'", "איפסולי", "לא", "איפסיל"]) ∧
    (slaughterFor 1 true = false ∧ disqualifies 1 true = true ∧ disqualifies 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InnerTeethUprooted
