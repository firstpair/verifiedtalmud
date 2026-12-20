import VerifiedTalmud.Catalog
/-! 5b:9. Rav Yehuda’s reading starts with matching kinds. The qualifying term preserves the case of some maternal signs, whether it is the ewe or the goat that gave birth. Contrast the mishna’s separate rule of maternal origin for eating. Hold that origin fixed while varying appearance, and compare the effect of maternal signs on firstborn status when kinds appear different. -/
namespace Talmud.AFirstbornWithSomeMaternalSigns
open Catalog

def words : List String := ["גמ׳", "תנן", "התם", "רחל", "שילדה", "מין", "עז", "ועז", "שילדה", "מין", "רחל", "פטור", "מן", "הבכורה", "ואם", "יש", "בו", "מקצת", "סימנין", "חייב"]
def context5bp10 : List String := ["מנא", "הני", "מילי", "אמר", "רב", "יהודה", "דאמר", "קרא", "(במדבר", "יח,", "יז)", "אך", "בכור", "שור", "שיהא", "הוא", "שור", "ובכורו", "שור", "בכור", "כשב", "שיהא", "הוא", "כשב", "ובכורו", "כשב", "בכור", "עז", "שיהא", "הוא", "עז", "ובכורו", "עז"]
def context5bp11 : List String := ["יכול", "אפי'", "יש", "בו", "מקצת", "סימנין", "ת\"ל", "אך", "חלק"]
def context5bp8 : List String := ["ומה", "הם", "באכילה", "בהמה", "טהורה", "שילדה", "כמין", "בהמה", "טמאה", "מותר", "באכילה", "וטמאה", "שילדה", "כמין", "בהמה", "טהורה", "אסור", "באכילה", "שהיוצא", "מן", "הטמא", "טמא", "והיוצא", "מן", "הטהור", "טהור:"]


def duty (matchesKind someSigns : Bool) := matchesKind || someSigns
def edible (cleanMother _looksClean : Bool) := cleanMother

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context5bp10.drop 3).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem features (same : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context5bp11.drop 0).take 6 = ["יכול", "אפי'", "יש", "בו", "מקצת", "סימנין"] ∧
     (words.drop 3).take 11 = ["רחל", "שילדה", "מין", "עז", "ועז", "שילדה", "מין", "רחל", "פטור", "מן", "הבכורה"] ∧
     (words.drop 14).take 6 = ["ואם", "יש", "בו", "מקצת", "סימנין", "חייב"]) ∧
    (duty same true ≠ duty same false ↔ same = false) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem differentQuestion (clean : Bool) :
    ((context5bp8.drop 18).take 8 = ["שהיוצא", "מן", "הטמא", "טמא", "והיוצא", "מן", "הטהור", "טהור:"] ∧
     (words.drop 11).take 3 = ["פטור", "מן", "הבכורה"]) ∧
    (edible clean true = edible clean false ∧ duty false true ≠ duty false false) := by
  refine ⟨by decide, ?_⟩
  cases clean <;> decide

end Talmud.AFirstbornWithSomeMaternalSigns
